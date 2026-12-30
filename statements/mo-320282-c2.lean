-- corrects: mo-320282
import Mathlib

/-!
# The Total Colouring Conjecture passes to Cartesian products, and to Cayley graphs of products

This is a known theorem (Zmazek and Žerovnik, 2002), not an open problem; only the Lean proof is
claimed. The site's review of 30 November 2026 flags the parent as not the question.

Source: https://mathoverflow.net/questions/320282 (vidyarthi, 2019).
Credit: @pankajarm

The problem text on Left to Solve, word for word (its double quotes written here as “ ”):

> Does the Total Coloring Conjecture hold for Cayley graphs of finitely generated abelian groups?
> Specifically: if the conjecture is proved for Cayley graphs of cyclic groups (with respect to
> suitable generating sets), does it follow for Cayley graphs of all finitely generated abelian
> groups (products of cyclic groups), taking as generating set the Cartesian product of the
> generating sets of the factors?
>
> **Definitions.** A *total coloring* of a simple graph $G=(V,E)$ colors $V\cup E$ so that
> adjacent vertices, adjacent edges, and each edge and its endpoints receive distinct colors;
> $\chi^T(G)$ is the least number of colors. The *Total Coloring Conjecture* (TCC):
> $\chi^T(G)\le\Delta(G)+2$, where $\Delta$ is the maximum degree.
>
> **Convention to fix.** The source says “generating set as the cartesian product of the
> individual generating sets”. Taken literally this is $S_1\times S_2\subset G_1\times G_2$. The
> Cartesian product of the two Cayley graphs corresponds instead to
> $(S_1\times\{0\})\cup(\{0\}\times S_2)$. A solution should state which generating set it uses.
>
> **Known (from the source):** the TCC is proved for complete graphs, trees, cycles, complete
> multipartite graphs, graphs of maximum degree $3,4,5$, planar graphs of maximum degree
> $\ge6$, and some graphs of high degree; it is open in general.
>
> **What counts as a solution:** a proof that the product approach works in this setting (TCC
> for the cyclic factors implies TCC for the product group with the stated generating set), or
> a proof of TCC for these Cayley graphs, or a counterexample.

The parent statement proves one of the known cases (total colourings of odd complete graphs)
and not the question. This edition answers the question yes, with the generating set
`(S₁ × {0}) ∪ ({0} × S₂)`, the site's second convention, for which the Cayley graph of the
product is the Cartesian product `□` of the Cayley graphs. The literal set `S₁ × S₂` is not
treated: for symmetric sets it gives the direct (tensor) product, to which this argument does not
apply.

The answer is a known theorem: B. Zmazek and J. Žerovnik, *Behzad-Vizing conjecture and
Cartesian-product graphs*, Appl. Math. Lett. 15 (2002) 781-784 (also CTW 2004, Theorem 1):
if `Δ(G) ≤ Δ(H)` then `χ''(G □ H) ≤ Δ(G) + χ''(H)`. Their colouring: a Vizing edge colouring
`e` of `G` with `d + 1` colours, a proper colouring `p` of `G` into `ℤ/k`, a total colouring
`t` of `H` into `ℤ/k`, and in the copy of `H` at `g` the colours `t + p(g)`, where residue 0 is
replaced by an edge colour missing at `g`. Stated here:

1. (the lemma, in the form the proof gives) if every vertex of `G` has at most `d` neighbours,
   `d + 1 ≤ k` and `H` is totally `k`-colourable, then `G □ H` is totally `(d + k)`-colourable;
   graphs may be infinite;
2. if `G` and `H` satisfy TCC, so does `G □ H`;
3. for additive groups `A`, `B` and any `S ⊆ A`, `T ⊆ B`, Mathlib's Cayley graph `addCayley`
   of `A × B` for `S ×ˢ {0} ∪ {0} ×ˢ T` equals `addCayley S □ addCayley T`, so TCC passes from
   the two factors to it;
4. for any `r`, `n : Fin r → ℕ` and `Sᵢ ⊆ ℤ/nᵢ` (with `ZMod 0 = ℤ`, so infinite cyclic factors are
   included): if each `addCayley Sᵢ` satisfies TCC, so does the Cayley graph of
   `∏ ℤ/nᵢ` for `⋃ᵢ Pi.single i '' Sᵢ`, which covers every finitely generated abelian group
   written as a product of cyclic groups; and the question's form, that TCC for all Cayley
   graphs of cyclic groups gives it for all these;
5. the example `C₃ □ C₃` (the Cayley graph of `ℤ/3 × ℤ/3` for `(±1, 0), (0, ±1)`, degree 4) is
   totally 5-colourable and not 4-colourable.

A total colouring is a vertex colouring `c` with an edge colouring `e : Sym2 V → α` (only its
values on edges matter) such that adjacent vertices, edges at a common vertex, and an edge and
its endpoints get distinct colours. TCC for `G` is stated as: for every `d` bounding all degrees
(`encard` of the neighbour sets, so an infinite neighbour set is never bounded), `G` is totally
`(d + 2)`-colourable; for a graph of bounded degree this is `χ''(G) ≤ Δ(G) + 2`.

Earlier work and credits. The lemma is not new; it is the Zmazek-Žerovnik theorem above, and we
do not claim it. The finite case of Vizing's theorem in our proof is adapted from
google-deepmind/formal-papers (PaperLib/Combinatorics/EdgeColoring/Vizing.lean, Apache 2.0) and
is not claimed; it is also in TauCeti (Combinatorics/SimpleGraph/Coloring/Edge/Vizing.lean) and in
jtraverso's Vizing files. What is claimed is only the Lean proof of the rest: the extension to
infinite graphs of bounded degree, the product colouring, and the Cayley graph statements.
DeepMind's formal-papers-2026 file for arXiv 2609.03411 (CartesianProduct.lean,
`boxProdAvdColoring`) builds a total colouring of `G □ H` from one of `H`, but only for
bipartite `G` and with one colour more; it does not give the statement here. The page's one
answer (soms, 31 January 2020) says that partial results are known for some classes of Cayley
graphs, and gives no proof of the question. On the question's
page C.F.G. pointed to a claimed proof of the whole conjecture on arXiv (2003.09658, 2020) and
the asker answered that its arguments seemed clumsy; nothing here relies on it.
-/

namespace OMA.S_mo_320282_c2

open SimpleGraph

/-- `c` (on vertices) and `e` (on edges) form a total colouring of `G`. -/
def IsTotalColoring {V α : Type} (G : SimpleGraph V) (c : V → α) (e : Sym2 V → α) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧
  (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → e s(u, v) ≠ e s(u, w)) ∧
  (∀ u v, G.Adj u v → e s(u, v) ≠ c u)

/-- `G` has a total colouring with `k` colours. -/
def TotalColorable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∃ e : Sym2 V → Fin k, IsTotalColoring G c e

/-- The Total Colouring Conjecture for `G`: if every degree is at most `d`, then `G` is
totally `(d + 2)`-colourable. -/
def TCC {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ d : ℕ, (∀ v, (G.neighborSet v).encard ≤ d) → TotalColorable G (d + 2)

theorem main :
    (∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (d k : ℕ),
      (∀ v, (G.neighborSet v).encard ≤ d) → d + 1 ≤ k → TotalColorable H k →
        TotalColorable (G.boxProd H) (d + k)) ∧
    (∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W), TCC G → TCC H → TCC (G.boxProd H)) ∧
    (∀ (A B : Type) [AddGroup A] [AddGroup B] (S : Set A) (T : Set B),
      addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T) = (addCayley S).boxProd (addCayley T) ∧
      (TCC (addCayley S) → TCC (addCayley T) →
        TCC (addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T)))) ∧
    (∀ (r : ℕ) (n : Fin r → ℕ) (S : ∀ i, Set (ZMod (n i))),
      (∀ i, TCC (addCayley (S i))) →
        TCC (addCayley (⋃ i, Pi.single i '' S i : Set (∀ i, ZMod (n i))))) ∧
    ((∀ (m : ℕ) (S : Set (ZMod m)), TCC (addCayley S)) →
      ∀ (r : ℕ) (n : Fin r → ℕ) (S : ∀ i, Set (ZMod (n i))),
        TCC (addCayley (⋃ i, Pi.single i '' S i : Set (∀ i, ZMod (n i))))) ∧
    (TotalColorable ((addCayley ({1, -1} : Set (ZMod 3))).boxProd (addCayley ({1, -1} : Set (ZMod 3)))) 5 ∧
      ¬ TotalColorable
        ((addCayley ({1, -1} : Set (ZMod 3))).boxProd (addCayley ({1, -1} : Set (ZMod 3)))) 4) := by
  sorry

end OMA.S_mo_320282_c2
