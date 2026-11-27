import fs from 'fs';
import path from 'path';
import { fileURLToPath } from 'url';
import https from 'https';
import http from 'http';
import yaml from 'js-yaml';
import { parseStringPromise } from 'xml2js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));

// --- CONFIGURAÇÕES ---
const POSTS_POR_BLOG = 30;
const SITE_URL = 'https://entreblogs.com.br';
const FEED_URL = `${SITE_URL}/feed-entreblogs.xml`;
const FEED_TITLE = 'Entreblogs';
const FEED_DESCRIPTION = 'Todas as postagens dos blogs participantes do Entreblogs';
const TIMEOUT_MS = 20000;
const USER_AGENT = 'Mozilla/5.0 (compatible; Entreblogs/1.0; +https://entreblogs.com.br)';

function fetchUrl(url, redirects = 0) {
  return new Promise((resolve, reject) => {
    if (redirects > 5) return reject(new Error('Too many redirects'));
    const lib = url.startsWith('https') ? https : http;
    const req = lib.get(url, {
      headers: {
        'User-Agent': USER_AGENT,
        'Accept': 'application/rss+xml, application/atom+xml, application/xml, text/xml, */*',
      },
      timeout: TIMEOUT_MS,
    }, (res) => {
      if ([301, 302, 303, 307, 308].includes(res.statusCode) && res.headers.location) {
        return resolve(fetchUrl(res.headers.location, redirects + 1));
      }
      if (res.statusCode !== 200) {
        res.resume();
        return reject(new Error(`HTTP ${res.statusCode}`));
      }
      const chunks = [];
      res.on('data', (chunk) => chunks.push(chunk));
      res.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
      res.on('error', reject);
    });
    req.on('timeout', () => { req.destroy(); reject(new Error('Timeout')); });
    req.on('error', reject);
  });
}

function getText(val) {
  if (!val) return '';
  if (typeof val === 'string') return val;
  if (Array.isArray(val)) return getText(val[0]);
  if (typeof val === 'object') return val._ || val.$t || '';
  return String(val);
}

function getLink(val) {
  if (!val) return '';
  if (typeof val === 'string') return val;
  if (Array.isArray(val)) {
    const alt = val.find(l => l?.$ && l.$.rel === 'alternate');
    if (alt) return alt.$.href || '';
    const first = val[0];
    if (first?.$) return first.$.href || '';
    return getText(first);
  }
  if (val?.$?.href) return val.$.href;
  return getText(val);
}

function decodeXmlEntities(value) {
  return String(value ?? '')
    .replace(/&(?:amp|#0*38|#x0*26);/gi, '&')
    .replace(/&(?:lt|#0*60|#x0*3c);/gi, '<')
    .replace(/&(?:gt|#0*62|#x0*3e);/gi, '>')
    .replace(/&(?:quot|#0*34|#x0*22);/gi, '"')
    .replace(/&(?:apos|#0*39|#x0*27);/gi, "'");
}

function decodeHtmlEntities(value) {
  const named = {
    nbsp: '&#160;', copy: '&#169;', reg: '&#174;', trade: '&#8482;',
    mdash: '&#8212;', ndash: '&#8211;', hellip: '&#8230;', lsquo: '&#8216;',
    rsquo: '&#8217;', ldquo: '&#8220;', rdquo: '&#8221;', bull: '&#8226;',
    middot: '&#183;', euro: '&#8364;', pound: '&#163;', yen: '&#165;',
    agrave: '&#224;', aacute: '&#225;', acirc: '&#226;', atilde: '&#227;',
    auml: '&#228;', ccedil: '&#231;', egrave: '&#232;', eacute: '&#233;',
    ecirc: '&#234;', euml: '&#235;', igrave: '&#236;', iacute: '&#237;',
    icirc: '&#238;', iuml: '&#239;', ntilde: '&#241;', ograve: '&#242;',
    oacute: '&#243;', ocirc: '&#244;', otilde: '&#245;', ouml: '&#246;',
    ugrave: '&#249;', uacute: '&#250;', ucirc: '&#251;', uuml: '&#252;',
    yacute: '&#253;', aelig: '&#230;', oelig: '&#339;', szlig: '&#223;',
    laquo: '&#171;', raquo: '&#187;', para: '&#182;', sect: '&#167;',
  };
  return value.replace(/&([a-z][a-z\d]+);/gi, (entity, name) => named[name.toLowerCase()] || entity);
}

function validHttpUrl(value, base) {
  try {
    const cleaned = decodeXmlEntities(value).trim().replace(/^['"]+|['"]+$/g, '');
    const url = new URL(cleaned, base);
    if (!['http:', 'https:'].includes(url.protocol)) return '';
    // URLs in RSS must be ASCII URLs; encode IRI characters and spaces.
    return url.href;
  } catch {
    return '';
  }
}

function normalizeParagraphTags(html) {
  const blockElements = new Set([
    'address', 'article', 'aside', 'blockquote', 'details', 'div', 'dl', 'fieldset',
    'figcaption', 'figure', 'footer', 'form', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6',
    'header', 'hgroup', 'hr', 'main', 'menu', 'nav', 'ol', 'pre', 'section', 'table', 'ul',
  ]);
  let paragraphOpen = false;

  const normalized = html.replace(/<\/?([a-z][\w:-]*)\b[^>]*>/gi, (tag, rawName) => {
    const name = rawName.toLowerCase();
    const closing = /^<\//.test(tag);

    if (name === 'p') {
      if (closing) {
        if (!paragraphOpen) return '';
        paragraphOpen = false;
        return tag;
      }
      const prefix = paragraphOpen ? '</p>' : '';
      paragraphOpen = true;
      return `${prefix}${tag}`;
    }

    if (!closing && paragraphOpen && blockElements.has(name)) {
      paragraphOpen = false;
      return `</p>${tag}`;
    }

    return tag;
  });

  return paragraphOpen ? `${normalized}</p>` : normalized;
}

function cleanDescription(value, baseUrl) {
  let html = decodeHtmlEntities(decodeXmlEntities(value))
    // Common named HTML entities are not valid in XML CDATA consumers.
    .replace(/&nbsp;?/gi, '&#160;')
    .replace(/&copy;/gi, '&#169;')
    .replace(/&reg;/gi, '&#174;')
    .replace(/&trade;/gi, '&#8482;')
    .replace(/&mdash;/gi, '&#8212;')
    .replace(/&ndash;/gi, '&#8211;')
    .replace(/&hellip;/gi, '&#8230;')
    // Remove active or document-level elements, including their contents.
    .replace(/<(script|style|iframe|svg|object|embed|form|head)\b[^>]*>[\s\S]*?<\/\1\s*>/gi, '')
    .replace(/<(script|style|iframe|svg|object|embed|form|head)\b[^>]*>[\s\S]*$/gi, '')
    .replace(/<(script|style|iframe|svg|link|object|embed|form|meta|head)\b[^>]*\/?\s*>/gi, '');

  // Remove event handlers and inline styles (including Office-specific CSS).
  html = html
    .replace(/\s+on[a-z][\w:-]*\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]+)/gi, '')
    .replace(/\s+style\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]+)/gi, '')
    .replace(/\s+(?:srcdoc|formaction)\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]+)/gi, '');

  // Resolve relative references so every URL in the item remains usable.
  html = html.replace(/\b(href|src|poster|cite)\s*=\s*(["'])(.*?)\2/gi, (match, attr, quote, raw) => {
    const url = validHttpUrl(raw, baseUrl);
    return url ? `${attr}=${quote}${xmlAttributeEscape(url)}${quote}` : '';
  });
  // Handle malformed feeds that put a quote inside the other quote style.
  html = html.replace(/\b(href|src|poster|cite)\s*=\s*(["'])(.*?)\1(?=\s|>|\/)/gi, (match, attr, quote, raw) => {
    const url = validHttpUrl(raw, baseUrl);
    return url ? `${attr}="${xmlAttributeEscape(url)}"` : '';
  });
  html = html.replace(/\b(href|src|poster|cite)\s*=\s*([^\s>]+)/gi, (match, attr, raw) => {
    const url = validHttpUrl(raw.replace(/["']+$/, ''), baseUrl);
    return url ? `${attr}="${xmlAttributeEscape(url)}"` : '';
  });

  // Strip all remaining tags that are forbidden in RSS descriptions while
  // retaining their readable contents and safe formatting.
  html = html
    // TOC is a non-standard wrapper used by some source blogs; keep its contents.
    .replace(/<\/?toc\b[^>]*>/gi, '')
    .replace(/<\/?(?:link|script|style|iframe|svg|o:p)\b[^>]*>/gi, '')
    .replace(/&(?!#\d+;|#x[\da-f]+;|amp;|lt;|gt;|quot;|apos;)/gi, '&amp;');

  return normalizeParagraphTags(html);
}

function xmlAttributeEscape(value) {
  return String(value).replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

function uniqueGuid(link, seen, identity) {
  let guid = link;
  let suffix = 2;
  while (seen.has(guid)) guid = `${link}${link.includes('?') ? '&' : '?'}entreblogs-guid=${encodeURIComponent(identity)}${suffix > 2 ? `-${suffix}` : ''}${suffix++}`;
  seen.add(guid);
  return guid;
}

async function buscarFeed(url) {
  try {
    const xml = await fetchUrl(url);
    // Remove DOCTYPE e entidades externas que causam o entity expansion error
    const xmlLimpo = xml
      .replace(/<!DOCTYPE[^>]*>/gi, '')
      .replace(/<!ENTITY[^>]*>/gi, '');
    const data = await parseStringPromise(xmlLimpo, { explicitArray: true, mergeAttrs: false });

    // RSS
    if (data?.rss?.channel) {
      const items = data.rss.channel[0]?.item || [];
      return items.slice(0, POSTS_POR_BLOG).map((item) => ({
        title: decodeXmlEntities(getText(item.title)),
        link: getText(item.link) || getText(item.guid),
        date: item.pubDate ? new Date(getText(item.pubDate)) : new Date(0),
        description: getText(item['content:encoded']) || getText(item.description),
        sourceUrl: url,
        blog: '',
      }));
    }

    // Atom
    if (data?.feed?.entry) {
      const entries = data.feed.entry || [];
      return entries.slice(0, POSTS_POR_BLOG).map((entry) => ({
        title: decodeXmlEntities(getText(entry.title)),
        link: getLink(entry.link),
        date: entry.updated ? new Date(getText(entry.updated)) : new Date(0),
        description: getText(entry.content) || getText(entry.summary),
        sourceUrl: url,
        blog: '',
      }));
    }

    console.warn(`  ✗ Formato não reconhecido: ${url}`);
    return [];
  } catch (err) {
    console.warn(`  ✗ Falhou: ${url} — ${err.message}`);
    return [];
  }
}

function xmlEscape(str) {
  return decodeXmlEntities(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&apos;');
}

async function main() {
  const ymlPath = path.join(__dirname, '..', '_data', 'participantes.yml');
  const participantes = yaml.load(fs.readFileSync(ymlPath, 'utf8'));

  const comFeed = participantes.filter((p) => p.feed && p.feed.trim() !== '');
  console.log(`Buscando feeds de ${comFeed.length} blogs...`);

  const resultados = await Promise.all(
    comFeed.map(async (p) => {
      console.log(`  → ${p.blog}`);
      const posts = await buscarFeed(p.feed);
      return posts.map((post) => ({ ...post, blog: p.blog }));
    })
  );

  const vistos = new Set();
  const todos = resultados
    .flat()
    .map((post) => {
      const feedBase = validHttpUrl(post.sourceUrl);
      let blogBase = feedBase || SITE_URL;
      try {
        blogBase = new URL('.', feedBase).href;
      } catch {
        // The global site URL remains the fallback for malformed feed URLs.
      }
      const link = validHttpUrl(post.link, blogBase);
      if (!link) return null;
      return { ...post, link, guid: uniqueGuid(link, vistos, post.blog || 'post') };
    })
    .filter(Boolean)
    .sort((a, b) => b.date - a.date);

  console.log(`Total de posts coletados: ${todos.length}`);

  const agora = new Date().toUTCString();
  const itens = todos
    .map((post) => `
  <item>
    <title>${xmlEscape(post.blog)} — ${xmlEscape(post.title)}</title>
    <link>${xmlEscape(post.link)}</link>
    <guid isPermaLink="false">${xmlEscape(post.guid)}</guid>
    <pubDate>${post.date.toUTCString()}</pubDate>
    <description><![CDATA[${cleanDescription(post.description, post.link).replace(/\]\]>/g, ']]]]><![CDATA[>')}]]></description>
  </item>`)
    .join('\n');

  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom">
  <channel>
    <title>${FEED_TITLE}</title>
    <link>${SITE_URL}</link>
    <atom:link href="${FEED_URL}" rel="self" type="application/rss+xml"/>
    <description>${FEED_DESCRIPTION}</description>
    <language>pt-br</language>
    <lastBuildDate>${agora}</lastBuildDate>
${itens}
  </channel>
</rss>`;

  const outputPath = path.join(__dirname, '..', 'feed-entreblogs.xml');
  fs.writeFileSync(outputPath, xml, 'utf8');
  console.log(`Feed global gerado em: ${outputPath}`);
}

main();
