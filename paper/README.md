# Building the paper

Generated documents and figures are excluded from version control. From the
repository root, first regenerate the paper figure:

```sh
python3 scripts/plot_caterpillar_polytopes.py --figure-only
```

Then build the paper in this directory with Tectonic:

```sh
tectonic main.tex
```

The Lean declaration links are generated from `lean-map.json` by
`scripts/paper_links.py`.
