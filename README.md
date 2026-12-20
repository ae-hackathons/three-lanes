# Three Lanes and the 4/3 conjecture

[Interactive experiment](https://ae-hackathons.github.io/three-lanes/) · [Fourteen-page paper](paper.pdf) · [Verification record](INDAGO.md)

How much can you shorten a road before the traveling salesman finds a cheaper tour? For 15 cities, try cutting the middle shortcut from 6 to 2. The best tour still costs 22. At 1.75 the optimum drops.

## What the result says

For the three-chain fractional solution studied by Benoit and Boyd (2008) and [Zhong](https://arxiv.org/abs/2102.04765), we characterize every metric attaining the known sharp ratio for this LP solution. Up to scaling, the set is precisely the metrics between a rectilinear distance and a support shortest-path distance. With mᵢ steps per lane it has one free dimension per cross pair of internal vertices, summed over each pair of lanes. We give a constructive stability bound and show its dependence on the longest row is necessary.

[Cook, Hougardy and Petrich](https://arxiv.org/abs/2603.12995) studied which LP extreme points are worst. Here we fix one such point and vary the metric. The general metric traveling salesman 4/3 conjecture remains open. This is a research preprint. Priority and independent peer review are unconfirmed.

## Revision 3 · Beyond rings

[Sections 10–13](https://ae-hackathons.github.io/three-lanes/paper.pdf#page=11) give a candidate proof of the 4/3 bound for **arbitrary networks of half-weight squares joined by unit paths**. The key is to align perfect matching samples across two-edge cuts, leaving at most one disagreement per starting circuit. The argument also gives a sufficient cost test for unequal weights. A 36-city example defeats that test. The unrestricted conjecture remains open.

[Align.lean](Align.lean) verifies the reserve forest assignment, sample alignment, active degrees, splicing and cost lemmas. Edmonds' theorem and the overall graph construction remain paper arguments. No independent referee decision or priority claim.

Run `python3 networks.py` to check 362 networks, 1,122 walks and the 36-city obstruction. The finite matching pools are verified explicitly. General existence uses Edmonds' theorem.

## Revision 2 · Attempting the full conjecture

**The unrestricted bound is still open.** The second half of the paper develops three steps.

1. [Ports.lean](Ports.lean) verifies a reduction valid at every size. It transfers cut feasibility, cost and existence of an affordable spanning walk between the original input and a fixed bipartite template. The reduction preserves a strict violation if one exists.
2. [Switches.lean](Switches.lean) proves the weighted contact-graph partition criterion. Section 6 applies it to merging circuits in square solutions. In particular it yields 4/3 for half-weight squares whose contracted graph is simple and 3-vertex-connected.
3. [RingBound.lean](RingBound.lean) verifies numerical certificates for the sharp bound on an n-cell ring with m steps per rail. Its maximum tour/LP ratio at this LP solution is **1 + 1 / (2 + 4/m + n/(n−2))**. Support-only Hamiltonian cycles can approach twice LP cost under different pricing. Allowing revisits before shortcutting is essential to this approach.

Some graph and walk arguments remain on paper. No full Lean proof of the conjecture or of all the graph constructions is claimed. For background see [Haddadan and Newman](https://arxiv.org/abs/1907.02120) and [Jin, Klein and Williamson](https://arxiv.org/abs/2211.04639).

## Reproduce

Use Python 3.10+ with assertions enabled, no external packages.

```sh
python3 verify.py
python3 rings.py
```

The ring DP checks 198 exact optima including 66 instances at the sharp ratio. For the earlier three-chain experiment the expected totals are 60 plus 9 model tours, 912 plus 180 closing walks and two stretched examples. The solver uses integer distances and subset dynamic programming. The least common multiple of the row lengths is squared for the interior metric.

For the formal lemmas install Lean with elan. The repository pins Lean and Mathlib 4.19.0. From this directory run

```sh
lake exe cache get
lake build
for f in Lanes Ports Switches RingBound Align; do lake env lean -DwarningAsError=true "$f.lean" || exit 1; done
```

The printed axiom lists should contain only propext, Classical.choice and Quot.sound. See Sections 4, 9 and 13 for the boundary between checked lemmas and paper proofs. Build the PDF with two passes of pdflatex on paper.tex.

## Browser experiment

Open index.html directly. Use Node 20+ to run `node test.cjs` for 125 settings. Each price inserts one undirected edge into the upper metric. We recompute shortest distances and solve TSP exactly. Below the threshold the displayed fractional cost is a feasible plan. The demo makes no claim that this plan remains optimal there. The Indago archive contains the paper source, Lean project and independent Python checks. Browser files are separate.

Tiago de Gaspari · Math Hackathon · December 2026. OpenAI Codex assisted with research, derivation, exposition, coding and testing.
