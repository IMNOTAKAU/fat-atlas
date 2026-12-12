"use strict";

const byId = id => document.getElementById(id);
const params = new URLSearchParams(location.search);
const repository = "https://github.com/IMNOTAKAU/fat-atlas";
const verdicts = ["supported", "contradicted", "inconclusive"];
const metricLabels = new Map([["logrank_z", "Log-rank z"], ["p_value", "p-value"]]);
const escapeHTML = value => String(value).replace(/[&<>"']/g, ch => ({
  "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
})[ch]);
const capitalize = text => text[0].toUpperCase() + text.slice(1);
const plural = (number, noun) => `${number} ${noun}${number === 1 ? "" : "s"}`;
const icon = name => `<svg><use href="#${name}"/></svg>`;
const external = (url, label) =>
  `<a href="${escapeHTML(url)}">${escapeHTML(label)} ${icon("out")}</a>`;

function verdict(value) {
  return `<span class="verdict ${value}">${icon(value)}${capitalize(value)}</span>`;
}

function findingUrl(id, claim) {
  const url = new URLSearchParams({ id });
  if (claim) url.set("claim", claim);
  return "?" + escapeHTML(url);
}

// Plates are optional. New records publish directly from the index.
const plates = {
  "FAT-000003": ["mice.png", "Common mice · Albin Mesnel"],
  "FAT-000002": ["acarbose.png", "Acarbose · Jynto"],
  "FAT-000001": ["cell.jpg", "Breast cancer cell · National Cancer Institute"]
};

function plate(id) {
  const illustration = plates[id];
  if (!illustration) return "";
  const [file, caption] = illustration;
  return `<div class="plate ${file.split(".")[0]}" title="${caption}"><img src="plates/${file}"></div>`;
}

function findingRow(f, search) {
  const match = search && f.claims.find(c =>
    (c.id + " " + c.statement).toLowerCase().includes(search));
  return `<a class="row" href="${findingUrl(f.id, match?.id)}">
    <div class="byline">
      ${verdict(f.verdict)}
      <span>${escapeHTML(f.topic)}</span>
      <span>${plural(f.claims.length, "claim")}</span>
    </div>
    <h2>${escapeHTML(f.title)}</h2>
    <p>${escapeHTML(f.summary)}</p>
    ${match ? `<div class="match">
      <div>Matching claim ${verdict(match.verdict)}</div>
      ${escapeHTML(match.statement)}
    </div>` : ""}
    <div class="citation"><code>${escapeHTML(f.id)}</code><span>${escapeHTML(f.repo.split("/")[0])}</span>${f.formal ? "<span>Lean checked</span>" : ""}</div>
    ${plate(f.id)}
  </a>`;
}

function catalog(data) {
  const query = byId("query");
  const topic = byId("category");
  const status = byId("status");
  const topics = [...new Set(data.map(f => f.topic))].sort();
  const searchIndex = data.map(f => [f.id, f.title, f.summary, f.repo, f.topic,
    ...f.claims.flatMap(c => [c.id, c.statement])].join(" ").toLowerCase());

  // The compact and wide controls share one selection and the same URL.
  function filter(select, container, values, label, property) {
    const options = ["", ...values].map(value => {
      const text = property === "verdict" && value ? capitalize(value) : value || label;
      select.add(new Option(text, value));
      const button = document.createElement("button");
      button.innerHTML = `<span>${property === "verdict" && value ? icon(value) : ""}${escapeHTML(text)}</span><small></small>`;
      if (property === "verdict" && value) button.className = value;
      button.onclick = () => {
        select.value = value;
        update();
      };
      container.append(button);
      return {button, value};
    });
    const selected = params.get(property === "verdict" ? "status" : property);
    if (values.includes(selected)) select.value = selected;
    select.onchange = update;
    return rows => {
      for (const {button, value} of options) {
        const count = value ? rows.filter(f => f[property] === value).length : rows.length;
        button.classList.toggle("chosen", select.value === value);
        button.lastElementChild.textContent = count;
      }
    };
  }

  const updateTopics = filter(topic, byId("topics"), topics, "All topics", "topic");
  const updateVerdicts = filter(status, byId("verdicts"), verdicts, "All verdicts", "verdict");
  query.value = params.get("q") || "";
  query.oninput = update;

  function update() {
    const search = query.value.trim().toLowerCase();
    const matches = data.filter((_, i) => searchIndex[i].includes(search));
    const hasTopic = f => !topic.value || topic.value === f.topic;
    const hasVerdict = f => !status.value || status.value === f.verdict;
    updateTopics(matches.filter(hasVerdict));
    updateVerdicts(matches.filter(hasTopic));
    const rows = matches.filter(f => hasTopic(f) && hasVerdict(f));
    const url = new URLSearchParams();
    if (search) url.set("q", query.value);
    if (status.value) url.set("status", status.value);
    if (topic.value) url.set("topic", topic.value);
    history.replaceState(null, "", location.pathname + (url.size ? "?" + url : ""));

    byId("count").textContent = plural(rows.length, "finding");
    byId("claim-count").textContent = plural(rows.reduce((n, f) => n + f.claims.length, 0), "claim");
    byId("results").innerHTML = rows.map(f => findingRow(f, search)).join("") ||
      `<div class="empty"><h2>No matching findings</h2><button id="clear">Clear search and filters</button></div>`;
    if (!rows.length) {
      byId("clear").onclick = () => {
        query.value = topic.value = status.value = "";
        update();
        query.focus();
      };
    }
  }
  update();
  byId("catalog").hidden = false;
}

function decision(f, claim) {
  const {dependencies, rule, metrics} = claim;
  if (dependencies.length) {
    const links = dependencies.map(id => {
      const premise = f.claims.find(c => c.id === id);
      return `<a class="dependency" title="${escapeHTML(premise.statement)}" href="${findingUrl(f.id, id)}">
        ${verdict(premise.verdict)}<span>${escapeHTML(id)}</span>${icon("back")}
      </a>`;
    });
    return `<div class="decision"><p>Requires all of these claims</p>${links.join("")}</div>`;
  }
  if (metrics == null) return "";

  // Use the published values, including missing measurements, at full precision.
  let entries;
  if (rule.greater && Array.isArray(metrics)) {
    entries = [[rule.greater[0], metrics[0]], ["Must exceed", metrics[1]]];
    if (typeof rule.greater[1] === "string") entries[1][0] += " " + rule.greater[1];
  } else if (rule.interval_above_zero && Array.isArray(metrics)) {
    entries = [["Lower bound", metrics[0]], ["Upper bound", metrics[1]]];
  } else if (rule.share_above_pct) {
    entries = [["Count", metrics.count], ["Total", metrics.total], ["Must exceed", metrics.percent + "%"]];
  } else if (!Array.isArray(metrics) && typeof metrics === "object") {
    entries = Object.entries(metrics).map(([key, value]) => [metricLabels.get(key) || key, value]);
  } else {
    return "";
  }
  return `<dl class="decision">${entries.map(([label, value]) =>
    `<div><dt>${escapeHTML(label)}</dt><dd>${value == null ? "Missing" : escapeHTML(value)}</dd></div>`
  ).join("")}</dl>`;
}

function claimRow(f, c, target) {
  const primary = f.focus === c.id;
  const raw = JSON.stringify({rule: c.rule, metrics: c.metrics}, null, 2);
  return `<details class="claim" id="claim-${escapeHTML(c.id)}" ${target === c.id ? "open" : ""}>
    <summary>
      ${verdict(c.verdict)}
      <span>${primary ? '<b>Primary claim</b>' : ""}${escapeHTML(c.statement)}</span>
      ${icon("down")}
    </summary>
    <div class="inspection">
      <a href="${findingUrl(f.id, c.id)}">${icon("link")} ${escapeHTML(c.id)}</a>
      ${decision(f, c)}
      <details class="raw"><summary>Rule and metrics ${icon("down")}</summary><pre>${escapeHTML(raw)}</pre></details>
    </div>
  </details>`;
}

function evidence(links, type, description) {
  return `<div class="check">
    <strong>${type}</strong><span>${links.length}</span>
    <p>${description}</p>
    ${links.map((url, i) => external(url, "Evidence " + (i + 1))).join(" ")}
  </div>`;
}

function resources(f, data) {
  const src = `https://github.com/${f.repo}/blob/${f.revision}/`;
  const report = `files/${escapeHTML(f.id)}`;
  const next = data.filter(n => n.previous === f.id);
  const command = `fat reproduce ${f.id} --lean`;
  const challenge = repository + "/issues/new?title=" + encodeURIComponent("Challenge " + f.id);
  return `<aside class="resources">
    <section id="evidence">
      <h2>Evidence</h2>
      <div class="check"><strong>Lean checked</strong>${icon("supported")}
        <p>Lean verified the decision rules and claim dependencies against the published inputs.</p>
      </div>
      ${evidence(f.reproductions, "Computational reproductions", "Independent runs from raw data.")}
      ${evidence(f.replications, "Empirical replications", "Independent tests with new observations.")}
      ${f.reproductions.length || f.replications.length ? "<p>Counts include attempts with any outcome.</p>" : ""}
      ${external(challenge, "Challenge this finding")}
    </section>
    <section id="reproduce">
      <h2>Reproduce the report</h2>
      <div class="command">
        <code id="command">${escapeHTML(command)}</code>
        <button id="copy" title="Copy command">${icon("copy-icon")}</button>
      </div>
      <p>This checks the published inputs and report. For a snapshot, use the raw replay guide to recompute the measurements.</p>
      <nav>${external("https://github.com/IMNOTAKAU/fat", "Install Fat")} ${external(src + "README.md", "Raw replay guide")}</nav>
    </section>
    <section class="files" id="files">
      <h2>Study files</h2>
      ${external(src + f.study, "Pinned study")}
      <a href="${report}.json">Report <span>JSON</span></a>
      <a href="${report}.lean">Lean certificate <span>LEAN</span></a>
      ${f.previous ? `<a href="${findingUrl(f.previous)}">Previous record ${escapeHTML(f.previous)}</a>` : ""}
      ${next.map(n => `<a href="${findingUrl(n.id)}">Follow-up ${escapeHTML(n.id)}</a>`).join("")}
    </section>
  </aside>`;
}

async function copyCommand() {
  const command = byId("command");
  const button = byId("copy");
  try {
    await navigator.clipboard.writeText(command.textContent);
    button.innerHTML = icon("supported");
    button.title = "Copied";
  } catch {
    const range = document.createRange();
    range.selectNodeContents(command);
    const selection = window.getSelection();
    selection.removeAllRanges();
    selection.addRange(range);
    button.title = "Command selected";
  }
  setTimeout(() => {
    button.innerHTML = icon("copy-icon");
    button.title = "Copy command";
  }, 1800);
}

function detail(data) {
  const f = data.find(item => item.id === params.get("id"));
  const page = byId("detail");
  page.hidden = false;
  if (!f) {
    page.innerHTML = '<div class="empty"><h1>Finding unavailable</h1><a href="./">All findings</a></div>';
    return;
  }
  document.title = `${f.id} · ${f.title}`;
  const requested = params.get("claim");
  const target = f.claims.find(c => c.id === requested)?.id || f.focus;
  const ordered = [...f.claims].sort((a, b) => Number(b.id === f.focus) - Number(a.id === f.focus));
  const source = `https://github.com/${f.repo}/blob/${f.revision}/${f.study}`;

  const options = verdicts.map(value => {
    const count = f.claims.filter(c => c.verdict === value).length;
    return count ? `<option value="${value}">${capitalize(value)} (${count})</option>` : "";
  }).join("");

  page.innerHTML = `
    <a class="back" href="./">${icon("back")} All findings</a>
    <header class="finding">
      <div>
        <div class="byline">${verdict(f.verdict)}<span>${escapeHTML(f.topic)}</span><span>${escapeHTML(f.id)}</span></div>
        <h1>${escapeHTML(f.title)}</h1>
        <p>${escapeHTML(f.summary)}</p>
        <div class="citation">${external(source, f.repo)}<code>${escapeHTML(f.revision.slice(0, 9))}</code><span>Fat ${escapeHTML(f.fat)}</span></div>
      </div>
      ${plate(f.id)}
    </header>
    <nav class="shortcuts"><a href="#evidence">Evidence ${icon("down")}</a><a href="#reproduce">Reproduce ${icon("down")}</a><a href="#files">Study files ${icon("down")}</a></nav>
    <div class="record">
      <section id="claims">
        <div class="claim-tools">
          <h2 id="visible-claims">${plural(f.claims.length, "claim")}</h2>
          <label class="picker">
            <select id="claim-verdict" title="Filter claims by verdict">
              <option value="">All verdicts</option>
              ${options}
            </select>${icon("down")}
          </label>
        </div>
        ${ordered.map(c => claimRow(f, c, target)).join("")}
      </section>
      ${resources(f, data)}
    </div>`;
  byId("copy").onclick = copyCommand;
  byId("claim-verdict").onchange = event => {
    const value = event.target.value;
    const claims = byId("claims");
    let visible = 0;
    for (const c of ordered) {
      const row = byId("claim-" + c.id);
      row.hidden = Boolean(value && c.verdict !== value);
      if (!row.hidden) visible++;
    }
    byId("visible-claims").textContent = plural(visible, "claim");
    if (claims.getBoundingClientRect().top < 0) claims.scrollIntoView();
  };
  const destination = byId(location.hash.slice(1)) || (requested === target && byId("claim-" + target));
  if (destination) document.fonts.ready.then(() => destination.scrollIntoView());
}

async function start() {
  byId("loading").textContent = "Loading the index…";
  const response = await fetch("index.json");
  if (!response.ok) throw Error("Registry unavailable");
  const data = (await response.json()).reverse();
  if (params.has("id")) detail(data);
  else catalog(data);
  byId("loading").hidden = true;
}

start().catch(() => {
  byId("loading").innerHTML = 'Could not load the registry. <a href="">Try again</a> or <a href="index.json" download>download the index</a>.';
});
