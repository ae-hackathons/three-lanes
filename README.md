# Three Lanes and the 4/3 conjecture

[Interactive experiment](https://ae-hackathons.github.io/three-lanes/) · [Five-page paper](paper.pdf) · [Verification record](INDAGO.md)

How much can you shorten a road before the traveling salesman finds a cheaper tour? For 15 cities, try cutting the middle shortcut from 6 to 2. The best tour still costs 22. At 1.75 the optimum drops.

## What the result says

For the three-chain fractional solution studied by Benoit and Boyd (2008) and [Zhong](https://arxiv.org/abs/2102.04765), we characterize every metric attaining the known sharp ratio for this LP solution. Up to scaling, the set is precisely the metrics between a rectilinear distance and a support shortest-path distance. With mᵢ steps per lane it has one free dimension per cross pair of internal vertices, summed over each pair of lanes. We give a constructive stability bound and show its dependence on the longest row is necessary.

[Cook, Hougardy and Petrich](https://arxiv.org/abs/2603.12995) studied which LP extreme points are worst. Here we fix one such point and vary the metric. The general metric traveling salesman 4/3 conjecture remains open. This is a research preprint. Priority and independent peer review are unconfirmed.

## Reproduce

Use Python 3.10+ with assertions enabled, no external packages.

```sh
python3 verify.py
```

Expected totals are 60 plus 9 model tours, 912 plus 180 closing walks and two stretched examples. The solver uses integer distances and subset dynamic programming. The least common multiple of the row lengths is squared for the interior metric.

For the formal lemmas install Lean with elan. The repository pins Lean and Mathlib 4.19.0. From this directory run

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Lanes.lean
```

The six printed axiom lists should contain only propext, Classical.choice and Quot.sound. See Section 4 for the boundary between checked lemmas and paper proofs. Build the PDF with two passes of pdflatex on paper.tex.

## Browser experiment

Open index.html directly. Use Node 20+ to run `node test.cjs` for 125 settings. Each price inserts one undirected edge into the upper metric. We recompute shortest distances and solve TSP exactly. Below the threshold the displayed fractional cost is a feasible plan. The demo makes no claim that this plan remains optimal there. The Indago archive contains the paper source, Lean project and independent Python checks. Browser files are separate.

Tiago de Gaspari · Math Hackathon · December 2026. OpenAI Codex assisted with research, derivation, exposition, coding and testing.
