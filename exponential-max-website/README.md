# Unrolling the Maximum: Exponential Width in Two Hidden ReLU Layers — Interactive Website

Self-contained static proof exposition and interactive formula unroller accompanying the Lean 4 formalization in [`MaxCaterpillar/Exponential/`](https://github.com/JayPiZimmermann/Max_Caterpillar/tree/main/MaxCaterpillar/Exponential).

## Requirements

**None.** Every page is pre-rendered static HTML, CSS, WOFF2 math fonts, and vanilla JavaScript (with KaTeX bundled locally under `assets/` for the interactive unroller in Chapter II). There are zero npm/Python package dependencies, zero build steps, and zero external CDN requests.

## Run locally

Serve this directory with any static HTTP server—for example, using Python's built-in standard library:

```sh
python3 -m http.server 8000
```

Then open <http://localhost:8000/> (or <http://localhost:8000/exponential-max-tutorial.html>) in a browser.

## Deploy

Upload or point any static hosting provider directly at this directory (build command: *none*):

- **GitHub Pages:** Settings → Pages → *Deploy from a branch* (if this folder is named `docs/` or at the branch root).
- **Cloudflare Pages / Netlify / Vercel:** set the project root / publish directory to this folder and leave the build command empty.
- **Nginx / Caddy / Apache / S3:** serve this folder as static files (`index.html` redirects to `exponential-max-tutorial.html`).

## Contents

- `exponential-max-tutorial.html` — **Chapter I:** Strategy, inclusion–exclusion over subset averages, and binomial reduction to a single subset $L$ (with staged unrolling animation).
- `exponential-max-unrolling.html` — **Chapter II:** Implicit fixed-point equation, five equation-unrolling rules, and the two-mode exact-rational interactive formula unroller.
- `exponential-max-counting.html` — **Chapter III:** Structure of $t(x)$ at $r = 0$, elementary $2^{O(N)}$ width bound, escape from the $|[N] \setminus L|!$ blow-up, and properties behind base $8.8183$.
- `exponential-max-lean.html` — **Chapter IV:** Module-by-module Lean 4 guide linking directly to the public GitHub repository, and AI disclosure.
