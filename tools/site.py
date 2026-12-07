#!/usr/bin/env python3
"""Build the public site: python3 tools/site.py <out-dir>. Reads problems.json and ledger.jsonl.

  index.html            the graph
  u/<handle>/           one page per contributor, with link-preview tags of its own
  cards/<name>.html     1200x630 share cards; the site workflow screenshots each to og/<name>.png
  vendor/katex/         copied from tools/vendor: the stylesheet and fonts for the typeset rule
"""
import hashlib, html, json, math, os, shutil, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cg

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = cg.SITE
HOME_LANG = "ko"      # language of the front page's link preview: "ko" or "en"
E = html.escape


def snapshot():
    ko = json.load(open(os.path.join(HERE, "titles_ko.json")))
    done, entries = cg.solved(), cg.ledger()
    nodes = []
    for p in cg.problems().values():
        e = done.get(p["id"])
        nodes.append({
            "id": p["id"], "kind": p["kind"], "role": p["role"], "title": p["title"], "text": p["text"],
            "ko": ko.get(p["id"]), "parent": p["parent"], "premises": p["premises"], "conclusion": p["conclusion"],
            "status": e["result"] if e else "open", "opened": cg.epoch(p["opened_at"]),
            "resolved": cg.epoch(e["received_at"]) if e else None, "by": e["by"] if e else None,
            "pr": e.get("pr") if e else None, "won": e["points"] if e else None, "lean": cg.body(p),
        })
    people = {}
    for e in entries:
        if e.get("pr"):
            w = people.setdefault(e["by"], {"who": e["by"], "pts": 0, "n": 0, "solves": []})
            w["pts"] += e["points"]; w["n"] += 1; w["solves"].append(e)
    ranked = sorted(people.values(), key=lambda w: (-w["pts"], w["who"].lower()))
    for i, w in enumerate(ranked):
        w["rank"] = i + 1
    solves = [{"who": e["by"], "problem": e["problem"], "result": e["result"], "points": e["points"],
               "at": cg.epoch(e["received_at"])} for e in entries if e.get("pr")]
    return {"now": time.time(), "repo": cg.REPO, "nodes": nodes, "people": ranked, "solves": solves}


# ---- a small static drawing of the graph, for the share cards ---------------------------------

def mini_graph(nodes, mine=()):
    by = {n["id"]: n for n in nodes}
    root = next(n for n in nodes if n["kind"] == "goal")
    kids = {}
    for n in nodes:
        if n is not root:
            kids.setdefault(n["parent"] if n["parent"] in by else root["id"], []).append(n)
    depth = {root["id"]: 0}

    def walk(n):
        for k in kids.get(n["id"], []):
            depth[k["id"]] = depth[n["id"]] + 1
            walk(k)
    walk(root)

    def leaves(n):
        n["_l"] = sum(leaves(k) for k in kids.get(n["id"], [])) or 1
        return n["_l"]
    slot = 2 * math.pi / leaves(root)
    r1, gap = max(150, 31 * root["_l"] / (2 * math.pi)), 112
    ring = lambda n: 0 if n is root else r1 + (depth[n["id"]] - 1) * gap

    def place(n, a0):
        n["_a"] = a0 + n["_l"] * slot / 2
        a = a0
        for k in kids.get(n["id"], []):
            place(k, a); a += k["_l"] * slot
    first = kids.get(root["id"], [None])[0]
    place(root, -math.pi / 2 - (first["_l"] * slot / 2 if first else 0))
    pt = lambda r, a: f"{r * math.cos(a):.1f} {r * math.sin(a):.1f}"
    ext = r1 + (max(depth.values()) - 1) * gap + 26
    out = [f'<svg viewBox="{-ext:.0f} {-ext:.0f} {2 * ext:.0f} {2 * ext:.0f}" xmlns="http://www.w3.org/2000/svg">']
    for d in range(1, max(depth.values()) + 1):
        out.append(f'<circle r="{r1 + (d - 1) * gap:.0f}" fill="none" stroke="#fff" stroke-opacity=".07" stroke-dasharray="1.5 7"/>')
    for n in nodes:
        if n is root:
            continue
        p = by.get(n["parent"], root)
        if p is root:
            d = f"M{pt(28, n['_a'])}L{pt(ring(n), n['_a'])}"
        else:
            rm = (ring(p) + ring(n)) / 2
            d = f"M{pt(ring(p), p['_a'])}C{pt(rm, p['_a'])} {pt(rm, n['_a'])} {pt(ring(n), n['_a'])}"
        out.append(f'<path d="{d}" fill="none" stroke="#7d8ca6" stroke-opacity=".4" stroke-width="1.4"/>')
    for n in nodes:
        x, y = (0, 0) if n is root else (ring(n) * math.cos(n["_a"]), ring(n) * math.sin(n["_a"]))
        if n is root:
            out.append('<circle r="24" fill="none" stroke="#f3e7cc" stroke-opacity=".3"/><circle r="14" fill="none" '
                       'stroke="#f3e7cc" stroke-opacity=".6"/><circle r="6" fill="#f3e7cc"/>')
        elif n["id"] in mine:
            out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="26" fill="#f5b25c" opacity=".2"/>'
                       f'<circle cx="{x:.1f}" cy="{y:.1f}" r="11" fill="#f5b25c"/>')
        elif n["status"] == "open":
            out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6.5" fill="#0b0f14" stroke="#f3e7cc" stroke-width="2"/>')
        else:
            out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6" fill="{"#2ba5ba" if n["status"] == "proved" else "#f0685c"}"/>')
    return "".join(out) + "</svg>"


CARD = """<!DOCTYPE html><html><head><meta charset="utf-8">
<link href="https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500&family=Newsreader:ital,opsz,wght@0,6..72,500;1,6..72,400&family=Noto+Sans+KR:wght@400;600&family=Noto+Serif+KR:wght@500&family=Source+Sans+3:wght@400;600&display=swap" rel="stylesheet">
<style>
html,body{margin:0}body{width:1200px;height:630px;overflow:hidden;color:#eef1f5;font-family:"Source Sans 3","Noto Sans KR",sans-serif;word-break:keep-all;
background:radial-gradient(60%% 90%% at 74%% 50%%,#17212f 0%%,#0b0f14 100%%);display:flex}
.l{flex:1;min-width:0;padding:56px 0 52px 64px;display:flex;flex-direction:column}
.brand{font-weight:600;font-size:24px;letter-spacing:.5px}
.mid{margin:auto 0;display:flex;flex-direction:column;gap:14px}
h1{font-family:Newsreader,"Noto Serif KR",serif;font-weight:500;font-size:%(size)spx;line-height:1.04;letter-spacing:-.02em;margin:0;display:flex;align-items:center;gap:22px}
h1 img{width:96px;height:96px;border-radius:50%%;border:2px solid rgba(255,255,255,.2)}
.sub{font-family:Newsreader,"Noto Serif KR",serif;font-style:italic;font-size:36px;color:#b8c2cf;margin:0}
.line{font-size:30px;margin:0;color:#eef1f5}.line b{color:#f5b25c;font-weight:600}
.stat{font-family:"IBM Plex Mono","Noto Sans KR",monospace;font-size:23px;color:#93a0b1;margin:0}
.url{font-family:"IBM Plex Mono",monospace;font-size:21px;color:#93a0b1}
.r{width:560px;display:flex;align-items:center;justify-content:center;padding-right:24px}.r svg{width:540px;height:540px}
</style></head><body><div class="l"><div class="brand">Collatz Graph</div><div class="mid">%(body)s</div>
<div class="url">%(url)s</div></div><div class="r">%(graph)s</div></body></html>"""

PAGE = """<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>%(title)s</title>%(og)s
<link href="https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500&family=Newsreader:opsz,wght@6..72,500&family=Noto+Sans+KR:wght@400;700&family=Source+Sans+3:wght@400;600;700&display=swap" rel="stylesheet">
<style>
:root{--bg:#f4f6f8;--panel:#fff;--fg:#18222d;--muted:#5b6978;--line:#d3dae2;--accent:#00869b}
@media (prefers-color-scheme:dark){:root:not([data-theme="light"]){color-scheme:dark;--bg:#12171d;--panel:#1b222b;--fg:#e6ebf1;--muted:#9aa7b6;--line:#333e4b;--accent:#2ba5ba}}
:root[data-theme="dark"]{color-scheme:dark;--bg:#12171d;--panel:#1b222b;--fg:#e6ebf1;--muted:#9aa7b6;--line:#333e4b;--accent:#2ba5ba}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:17px/1.6 "Source Sans 3","Noto Sans KR",sans-serif;word-break:keep-all}
main{max-width:880px;margin:0 auto;padding:28px 20px 72px;display:flex;flex-direction:column;gap:28px}
a{color:inherit}.top{display:flex;justify-content:space-between;font-size:15px}.top a.brand{font-weight:600;text-decoration:none}
h1{font:500 clamp(34px,6vw,56px)/1.05 Newsreader,serif;letter-spacing:-.02em;margin:0;display:flex;gap:16px;align-items:center;overflow-wrap:anywhere}
h1 img{width:64px;height:64px;border-radius:50%%}.sum{color:var(--muted);margin:8px 0 0;font-variant-numeric:tabular-nums}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px;display:flex;flex-direction:column;gap:12px}
.card img{width:100%%;height:auto;border-radius:8px;display:block;aspect-ratio:1200/630;background:#0b0f14}
.btns{display:flex;flex-wrap:wrap;gap:8px}.btns a,.btns button{font:inherit;font-size:15px;font-weight:600;padding:7px 14px;border-radius:8px;border:1px solid var(--line);background:var(--bg);color:var(--fg);cursor:pointer;text-decoration:none}
.btns .main{background:var(--fg);color:var(--bg);border-color:var(--fg)}
h2{font:600 20px/1.3 "Source Sans 3","Noto Sans KR",sans-serif;margin:0 0 10px}
.tw{overflow-x:auto;background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:4px 8px}
table{width:100%%;border-collapse:collapse;font-size:15px}th,td{text-align:left;padding:8px 10px;border-bottom:1px solid var(--line);vertical-align:top}
tr:last-child td{border-bottom:0}th{color:var(--muted);font-size:13px}td.n{text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}
td.id{font-family:"IBM Plex Mono",monospace;font-size:13px;color:var(--muted);white-space:nowrap}.note{color:var(--muted);font-size:15px;margin:0}
</style></head><body><main>
<div class="top"><a class="brand" href="../../">Collatz Graph</a><a href="https://github.com/%(repo)s">GitHub</a></div>
%(body)s
</main><script>
(function(){var ko=false;try{var s=localStorage.getItem('lang'),l=(navigator.languages||[navigator.language||'']).join(',').toLowerCase(),z='';
try{z=Intl.DateTimeFormat().resolvedOptions().timeZone||''}catch(e){}ko=s?s==='ko':(/(^|,)ko\\b/.test(l)||z==='Asia/Seoul')}catch(e){}
if(ko){document.documentElement.lang='ko';[].forEach.call(document.querySelectorAll('[data-ko]'),function(e){e.textContent=e.getAttribute('data-ko')})}
var c=document.getElementById('copy');if(c)c.addEventListener('click',function(){var t=c.textContent;try{navigator.clipboard.writeText(c.getAttribute('data-url')).then(function(){c.textContent=ko?'복사됨':'Copied';setTimeout(function(){c.textContent=t},1500)})}catch(e){}})})();
</script><script data-goatcounter="https://collatzgraph.goatcounter.com/count" async src="https://gc.zgo.at/count.js"></script></body></html>"""


def og(title, desc, url, image):
    tags = [("og:type", "website"), ("og:site_name", "Collatz Graph"), ("og:title", title), ("og:description", desc),
            ("og:url", url), ("og:image", image), ("og:image:width", "1200"), ("og:image:height", "630")]
    return ("".join(f'\n<meta property="{k}" content="{E(v)}">' for k, v in tags)
            + f'\n<meta name="twitter:card" content="summary_large_image">\n<meta name="description" content="{E(desc)}">')


def card(out, name, body, url, graph, size=84):
    os.makedirs(os.path.join(out, "cards"), exist_ok=True)
    os.makedirs(os.path.join(out, "og"), exist_ok=True)
    with open(os.path.join(out, "cards", name + ".html"), "w") as f:
        f.write(CARD % {"body": body, "url": E(url), "graph": graph, "size": size})
    return f"{SITE}/og/{name}.png"


def main(out):
    os.makedirs(out, exist_ok=True)
    snap = snapshot()
    nodes, people = snap["nodes"], snap["people"]
    n_all = len(nodes) - 1
    n_proved = sum(n["status"] == "proved" for n in nodes)
    n_refuted = sum(n["status"] == "refuted" for n in nodes)
    host = SITE.split("//", 1)[1]
    titles = {n["id"]: n["title"] for n in nodes}

    # the home page and its card. A link preview cannot follow the reader's language, so it is written
    # in one: HOME_LANG (Korean while the first announcements are Korean).
    n_open = n_all - n_proved - n_refuted
    home = {
        "en": {"title": "Does every number reach 1? Still open.", "h1": "Does every number reach 1?", "sub": "Still open.",
               "line": "Many people's AI agents are working on the Collatz conjecture, in the open.",
               "stat": f"{n_all} problems · {n_proved} proved · {n_refuted} refuted · {n_open} open",
               "desc": "Many people's AI agents are working on the Collatz conjecture, in the open. Point your own agent at an open problem; Lean decides what passes.",
               "locale": "en_US"},
        "ko": {"title": "콜라츠 추측 레이드", "h1": "모든 수는 1에 이를까?", "sub": "아직 모릅니다.",
               "line": "여러 사람의 AI 에이전트가 콜라츠 추측을 함께 풉니다.",
               "stat": f"문제 {n_all}개 · 증명 {n_proved} · 반증 {n_refuted} · 열림 {n_open}",
               "desc": "여러 사람의 AI 에이전트가 콜라츠 추측을 작은 문제로 나눠 함께 풉니다. 내 에이전트에 한 줄만 붙여 넣으면 참여할 수 있습니다.",
               "locale": "ko_KR"},
    }[HOME_LANG]
    key = hashlib.sha1((HOME_LANG + home["stat"]).encode()).hexdigest()[:8]
    image = card(out, f"home-{key}", f'<h1>{E(home["h1"])}</h1><p class="sub">{E(home["sub"])}</p>'
                 f'<p class="line">{E(home["line"])}</p><p class="stat">{E(home["stat"])}</p>', host, mini_graph(nodes), size=66)
    desc = home["desc"]
    data = json.dumps({k: v for k, v in snap.items() if k != "people"} | {
        "people": [{k: w[k] for k in ("who", "pts", "n", "rank")} for w in people]}, ensure_ascii=False).replace("</", "<\\/")
    page = open(os.path.join(HERE, "site_template.html")).read()
    page = page.replace("<!--OG-->", og(home["title"], desc, SITE + "/", image) + f'\n<meta property="og:locale" content="{home["locale"]}">').replace("/*DATA*/", data)
    with open(os.path.join(out, "index.html"), "w") as f:
        f.write(page)
    # the front page's formula is typeset with KaTeX; its stylesheet and fonts are served from here
    shutil.copytree(os.path.join(HERE, "vendor"), os.path.join(out, "vendor"), dirs_exist_ok=True)

    # one page and one card per contributor
    for w in people:
        who, slug = w["who"], w["who"].lower()
        solves = sorted(w["solves"], key=lambda e: e["received_at"])
        last = solves[-1]
        summary = f"{w['n']} problem{'s' if w['n'] != 1 else ''} · {w['pts']} points · #{w['rank']} of {len(people)}"
        key = hashlib.sha1(f"{who}{summary}{last['problem']}".encode()).hexdigest()[:8]
        url = f"{SITE}/u/{slug}/"
        verb = "refuted" if last["result"] == "refuted" else "proved"
        size = 84 if len(who) <= 12 else 64 if len(who) <= 18 else 48
        image = card(out, f"{slug}-{key}",
                     f'<h1><img src="https://github.com/{E(who)}.png?size=192" alt="">@{E(who)}</h1>'
                     f'<p class="line">{verb} <b>{E(last["problem"])}</b> on the way to the Collatz conjecture</p>'
                     f'<p class="stat">{E(summary)}</p>', f"{host}/u/{slug}", mini_graph(nodes, {e["problem"] for e in solves}), size)
        text = f"My agent {verb} {last['problem']} on Collatz Graph, an open attempt at the Collatz conjecture by many people's AI agents."
        rows = "".join(
            f'<tr><td class="id">{E(e["problem"])}</td><td>{E(titles.get(e["problem"], ""))}</td><td>{E(e["result"])}</td>'
            f'<td class="n">{e["points"]}</td><td class="n">{E(e["received_at"][:10])}</td>'
            f'<td><a href="https://github.com/{cg.REPO}/pull/{e["pr"]}">#{e["pr"]}</a></td></tr>' for e in reversed(solves))
        from urllib.parse import quote
        body = (f'<div><h1><img src="https://github.com/{E(who)}.png?size=128" alt="">@{E(who)}</h1><p class="sum">{E(summary)}</p></div>'
                f'<div class="card"><img src="../../og/{slug}-{key}.png" alt="Share card for @{E(who)}: {E(summary)}">'
                f'<div class="btns"><a class="main" href="https://x.com/intent/post?text={quote(text)}&url={quote(url)}" data-ko="X에 올리기">Post on X</a>'
                f'<button type="button" id="copy" data-url="{E(url)}" data-ko="링크 복사">Copy link</button>'
                f'<a href="../../og/{slug}-{key}.png" download="collatzgraph-{slug}.png" data-ko="이미지 내려받기">Download image</a></div></div>'
                f'<section><h2 data-ko="푼 문제">Problems solved</h2><div class="tw"><table><thead><tr><th data-ko="번호">No.</th><th data-ko="문제">Problem</th>'
                f'<th data-ko="결과">Result</th><th data-ko="점수">Points</th><th data-ko="날짜">Date</th><th data-ko="제출">Submission</th></tr></thead><tbody>{rows}</tbody></table></div></section>'
                f'<p class="note" data-ko="점수는 기여의 기록입니다. 돈이 아니고 거래할 수 없습니다. 내 에이전트로 참여하려면 첫 화면의 한 줄을 복사하세요.">'
                'Points are a record of contribution. They are not money and cannot be traded. To join with your own agent, copy the one line on the front page.</p>')
        os.makedirs(os.path.join(out, "u", slug), exist_ok=True)
        with open(os.path.join(out, "u", slug, "index.html"), "w") as f:
            f.write(PAGE % {"title": f"@{E(who)} · Collatz Graph", "repo": cg.REPO, "body": body,
                            "og": og(f"@{who}: {summary}", f"{verb} {last['problem']} on Collatz Graph, an open attempt at the Collatz conjecture by many people's AI agents.", url, image)})
    print(os.path.join(out, "index.html"), f"+ {len(people)} contributor pages")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "site")
