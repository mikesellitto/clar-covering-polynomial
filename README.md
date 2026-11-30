# A counterexample to the log-concavity conjecture of Li, Liu and Wang for Clar covering polynomials

This repository gives a counterexample to a conjecture of Guanru Li, Lily Li Liu and Yi Wang.
The conjecture says that the Clar covering polynomial of a hexagonal system has log-concave coefficients.
The counterexample is a hexagonal system with 52 hexagons. Lean 4 checks the proof. The Lean statement and the Lean proof are adapted from a Lean disproof of a different conjecture of the same paper by the GitHub user xor2k. See "Licence and credit".

Palomar registered the Lean proof as [PALOMAR-2026-11-30-000018](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000018&version=1). The registered commit is `6f13a0c3f2a20130afefe1b8278dce660bf5b30d`.

The unimodal conjecture of Zhang and Zhang for the same polynomial is not refuted.

## The conjecture

Source: Guanru Li, Lily Li Liu, Yi Wang, "Analytic properties of sextet polynomials of hexagonal systems", arXiv:1912.03680v2.
Semantic Scholar gives the journal version as J. Math. Chem. (2021), DOI 10.1007/s10910-021-01213-x. We read the arXiv version only.

The paper gives these definitions.

> A benzenoid system or hexagonal system is a finite connected plane graph without cut vertices in which every interior face is bounded by a regular hexagon of side length 1.

> Let H be a hexagonal system with at least one Kekulé structure (or perfect matching in graph theory). A Clar cover of H is a spanning subgraph of H each (connected) component of which is either a hexagon or an edge. A resonant pattern of H is a set of hexagons of a Clar cover of H. The Clar number C(H) of H is the maximum number of hexagons in a resonant pattern of H.

> A hexagonal system H is cata-condensed if no three hexagons of H have a common vertex, and peri-condensed otherwise.

> Let a_0, a_1, ..., a_n be a finite sequence of nonnegative numbers. [...] We say that the sequence is log-concave if a_(k−1) a_(k+1) ≤ a_k^2 for 0 < k < n, and unimodal if a_0 ≤ a_1 ≤ ··· ≤ a_m ≥ a_(m+1) ≥ ··· ≥ a_n for some m.

> In 1996, H. Zhang and F. Zhang [ZZ96a] introduced the concept of Clar covering polynomial χ(H, x) of a hexagonal system H: χ(H, x) = Σ_(k=0)^(C(H)) c(H, k) x^k, where c(H, k) denote the number of Clar covers of H having precisely k hexagons.

Section 4 of the paper ("Further work") contains four conjectures. The conjecture of this repository is the third one.
Its TeX label is `ccp-lc`. The arXiv version gives it the number 4.3. We did not compare the number with the journal version.

> Numerical results suggest the following log-concave conjecture.
>
> Conjecture. The Clar covering polynomial of a hexagonal system has log-concave coefficients.

The paper does not say which numerical results the authors have for this conjecture.
For the sextet polynomial the paper says that the authors checked all hexagonal systems with at most 5 hexagons.

The paper of Yan-Ting Xie, Yong-De Feng and Shou-Jun Xu, "A relation between the cube polynomials of partial cubes and the clique polynomials of their crossing graphs" (arXiv:2303.14671v2, J. Graph Theory 106 (2024)), repeats the conjecture. It says:

> Although Conjecture [...] associated with median graphs is false, the conjecture on the resonance graphs of hexagonal systems (a subclass of median graphs) is still open.

Other conjectures of the same section:

- Conjecture 4.1 says that the sextet polynomial has log-concave coefficients. This repository does not treat it. See "Prior work".
- Conjecture 4.2 is Conjecture 8 of Zhang and Zhang: the Clar covering polynomial has unimodal coefficients. The counterexample of this repository has unimodal coefficients. Thus this conjecture is not refuted.
- Conjecture 4.4 says that a polynomial φ(H, x) has log-concave coefficients. The paper says that Conjecture 4.4 implies Conjecture 4.3. Thus, if that argument of the paper is correct, Conjecture 4.4 is false too. Lean does not check this.

## The counterexample

The counterexample is the hexagonal system C52. It has 52 hexagons, 210 vertices and 261 edges.

Coordinates. The points of the triangular lattice are pairs (a, b) of integers. The two basis vectors have an angle of 60 degrees.
The six unit vectors are (1, 0), (0, 1), (−1, 1), (−1, 0), (0, −1), (1, −1).
A point (a, b) such that 3 divides a − b is the centre of a hexagon. The corners of the hexagon are the six points at distance 1 from the centre.

The centres of the 52 hexagons, with the indices 0 to 51:

```
 0 (-5, 4)       1 (-3, 3)       2 (-2, 1)       3 (0, 0)        4 (-3, 0)       5 (1, 1)
 6 (-2, -2)      7 (3, 0)        8 (4, 1)        9 (6, 0)       10 (3, 3)       11 (7, 1)
12 (7, -2)      13 (1, 4)       14 (9, 0)       15 (6, 3)       16 (9, -3)      17 (6, -3)
18 (0, 6)       19 (10, 1)      20 (7, 4)       21 (10, -5)     22 (7, -5)      23 (-2, 7)
24 (12, 0)      25 (6, 6)       26 (12, -6)     27 (6, -6)      28 (-3, 9)      29 (-3, 6)
30 (13, 1)      31 (7, 7)       32 (13, -8)     33 (7, -8)      34 (-5, 10)     35 (-5, 7)
36 (15, 0)      37 (12, 3)      38 (9, 6)       39 (6, 9)       40 (15, -9)     41 (12, -9)
42 (9, -9)      43 (6, -9)      44 (16, 1)      45 (13, 4)      46 (10, 7)      47 (7, 10)
48 (16, -8)     49 (13, -11)    50 (10, -11)    51 (4, -8)
```

A picture. Each number is the index of a hexagon, at the position of its centre. Two hexagons share an edge if and only if their numbers are neighbours in a row or neighbours on a diagonal between two rows.

```
                        47
                      39      46
                        31  38      45
                      25          37      44
34  28                  20          30  36
      23  18          15      19  24
35  29      13  10      11  14
                  08  09
00  01      05  07      12  16
      02  03          17      21  26      48
    04                  22          32  40
      06              27          41
                        33  42      49
                  51  43      50
```

Properties of C52 (the program `verify.py` checks each one):

- The hexagons are connected by shared edges.
- V − E + h = 210 − 261 + 52 = 1. Thus the union of the hexagons has no hole. A flood fill of the complement confirms this.
- C52 is cata-condensed: no vertex is a corner of three hexagons.
- No three hexagons are in a line.
- The graph of adjacent hexagons is a tree. It has 12 vertices of degree 1, 30 vertices of degree 2 and 10 vertices of degree 3.
- C52 has a Kekulé structure. The number of Kekulé structures is 123851055673.
- The graph of C52 has exactly 52 cycles of length 6. They are the 52 hexagons.
- C52 has 15 pairs of vertices at distance 1 that are not joined by an edge. This is permitted. The graph of a hexagonal system contains only the sides of its hexagons. The benzenoid [5]helicene has the same property.

## The numbers

The program `verify.py` gives these numbers. The Clar covering polynomial of C52 has degree 27. The coefficients c(C52, 0), ..., c(C52, 27) are:

```
123851055673, 1851369084747, 13224976620447, 60078166038156, 194855220104784,
480209018024280, 934391412793769, 1472534007694276, 1912917979753806, 2074062066657811,
1893352169682756, 1463824325032593, 961972964554354, 538219807821000, 256322864478483,
103695625357598, 35493416951619, 10215329200899, 2450173987672, 483687086466, 77230591407,
9729284733, 931910733, 63966954, 2826643, 62832, 201, 1
```

The last three coefficients are c(C52, 25) = 62832, c(C52, 26) = 201 and c(C52, 27) = 1.

201^2 = 40401 < 62832 = 62832 · 1.

Thus the inequality a_(k−1) a_(k+1) ≤ a_k^2 is false for k = 26, and 0 < 26 < 27.
The index 26 is the only index where the inequality is false. The coefficients are unimodal.

Lean proves less than the full polynomial. Lean proves c(C52, 27) = 1, c(C52, 26) ≤ 201 and c(C52, 25) ≥ 57957. Lean does not prove that the degree is 27. Lean proves that the degree is at least 27, and this is sufficient for 0 < 26 < n.
These three facts give c(C52, 26)^2 ≤ 40401 < 57957 ≤ c(C52, 25) · c(C52, 27).
The number 57957 is the number of sets of 25 pairwise disjoint hexagons of C52.

## What Lean proves

The definitions are in `lean/Challenge.lean` and, with the same text, in `lean/ClarCovering/Defs.lean`.

```lean
def unitVec : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

def cellDir : Finset (ℤ × ℤ) := {(2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2)}

def corners (c : ℤ × ℤ) : Finset (ℤ × ℤ) := unitVec.image fun d => c + d

def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := H.biUnion corners

def dedges (H : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  H.biUnion fun c => (corners c ×ˢ corners c).filter fun p => p.2 - p.1 ∈ unitVec

def IsHexagonalSystem (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (∀ c ∈ H, (3 : ℤ) ∣ c.1 - c.2) ∧
    (∀ c ∈ H, ∀ d ∈ H, Relation.ReflTransGen (fun x y => y ∈ H ∧ y - x ∈ cellDir) c d) ∧
    2 * (verts H).card + 2 * H.card = (dedges H).card + 2

def IsClarCover (H S : Finset (ℤ × ℤ)) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  S ⊆ H ∧ (∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (corners c) (corners d)) ∧
    M ⊆ dedges H ∧ (∀ e ∈ M, (e.2, e.1) ∈ M) ∧ (∀ e ∈ M, e.1 ∉ verts S) ∧
    ∀ v ∈ verts H, v ∉ verts S → ∃! e, e ∈ M ∧ e.1 = v

noncomputable def clarCount (H : Finset (ℤ × ℤ)) (k : ℕ) : ℕ :=
  Set.ncard {p : Finset (ℤ × ℤ) × Finset ((ℤ × ℤ) × (ℤ × ℤ)) |
    IsClarCover H p.1 p.2 ∧ p.1.card = k}

def ClarLogConcaveConjecture : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsHexagonalSystem H → 0 < clarCount H 0 →
    ∀ k : ℕ, clarCount H k * clarCount H (k + 2) ≤ clarCount H (k + 1) ^ 2

def C52 : Finset (ℤ × ℤ) := { the 52 centres of the list above }
```

The theorems are these.

```lean
theorem C52_card : C52.card = 52

theorem C52_verts_card : (verts C52).card = 210

theorem C52_dedges_card : (dedges C52).card = 522

theorem C52_isHexagonalSystem : IsHexagonalSystem C52

theorem clarCount_C52_zero_pos : 0 < clarCount C52 0

theorem clarCount_C52_27 : clarCount C52 27 = 1

theorem clarCount_C52_26_le : clarCount C52 26 ≤ 201

theorem le_clarCount_C52_25 : 57957 ≤ clarCount C52 25

theorem C52_not_logConcave : clarCount C52 26 ^ 2 < clarCount C52 25 * clarCount C52 27

theorem clarLogConcaveConjecture_false : ¬ ClarLogConcaveConjecture
```

Notes on the statements.

- A hexagonal system is given by the finite set `H` of the centres of its hexagons. The graph of `H` has the corners of the hexagons as vertices and the sides of the hexagons as edges. `dedges H` holds each edge in the two directions.
- `IsHexagonalSystem H` has four parts: `H` is not empty, each element of `H` is a centre, `H` is connected by steps between hexagons that share an edge, and the Euler formula V − E + h = 1 holds in the form 2V + 2h = card (dedges H) + 2. We read the Euler formula as "no hole". This reading is not formalized.
- `IsClarCover H S M` says that `S` is a set of pairwise disjoint hexagons of `H` and that `M` is a perfect matching of the other vertices. `M` holds each edge in the two directions. Thus one Clar cover of the paper is exactly one pair `(S, M)`.
- `clarCount H k` is c(H, k).
- `ClarLogConcaveConjecture` uses the inequality c(H, k) c(H, k + 2) ≤ c(H, k + 1)^2 for all k ≥ 0. For k + 2 > C(H) the inequality is true because c(H, k + 2) = 0. Thus the statement is equivalent to the inequality for 0 < k < n of the paper.
- `ClarLogConcaveConjecture` has the hypothesis `0 < clarCount H 0`: the system has a Kekulé structure. The paper defines Clar covers only for these systems. The theorem `clarLogConcaveConjecture_false` is also a disproof of the statement without the hypothesis.
- The proofs do not use `native_decide`. The kernel does each finite check (`decide +kernel`).
- All theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. See `lean/AXIOMS.txt`.

What Lean does not check about the words "hexagonal system":

- Lean does not contain the definition of the paper (a plane graph in which every interior face is a regular hexagon). Lean checks the four parts of `IsHexagonalSystem` for C52. The argument that these four parts are equivalent to the definition of the paper is in the header of `lean/Challenge.lean`. It is not formalized. The essential steps are these: a plane graph with regular unit hexagons as interior faces is a part of the hexagonal lattice, and the Euler formula says that there is no bounded face other than the hexagons of `H`.
- Lean does not prove that each hexagon component of a Clar cover is a hexagon of the system. The argument is: a cycle of length 6 of the hexagonal lattice bounds a lattice hexagon, and this hexagon belongs to the system because the system has no hole. For C52 the program `verify.py` confirms this by a count: the graph of C52 has exactly 52 cycles of length 6.
- Lean does not state that C52 is cata-condensed or that no three hexagons are in a line. The program `verify.py` checks the two properties. The Lean proof does not need them.

How the Lean proof works.

- Lower bounds (`length_le_clarCount`, `lower_bound`). The file `Data.lean` contains a Kekulé structure K of C52 in which each hexagon is alternating: each hexagon contains three edges of K. Let S be a set of pairwise disjoint hexagons. Remove from K the edges inside the hexagons of S. The result is a perfect matching of the other vertices. Thus each set S gives a Clar cover, and different sets give different Clar covers. The files `Lower1.lean` to `Lower6.lean` list the 57957 sets of 25 pairwise disjoint hexagons as bit masks, in 232 short lists. The kernel checks each short list with the function `chunkB`: the list is strictly increasing, and each bit mask gives 25 hexagons of which no two share an edge.
- Upper bounds (`upper_bound`). The 52 hexagons are divided into 27 parts. A part is one hexagon or two hexagons that share an edge. A set of pairwise disjoint hexagons has at most one hexagon in each part. Thus a set of 26 pairwise disjoint hexagons misses at most one part. The function `enumParts` enumerates these sets, and the theorem `enumParts_complete` shows that the enumeration is complete. For each set, the function `pmCount` gives an upper bound for the number of perfect matchings of the other vertices (`pmCount_sound`). The kernel checks that the sum of the bounds is at most 201 for 26 hexagons and at most 1 for 27 hexagons. A program outside Lean finds that the enumeration gives 174 sets of 26 hexagons and 1 set of 27 hexagons.

## Computed data that Lean does not check

The program `verify.py` calculated the data in this section. Lean does not check this data.

- The full list of the 28 coefficients in the section "The numbers".
- The index 26 is the only index where log-concavity fails. The coefficients are unimodal.
- The numbers of sets of pairwise disjoint hexagons of C52 with 25, 26, 27 and 28 elements are 57957, 174, 1 and 0.
- The Clar covering polynomials of benzene (x + 2), naphthalene (2x + 3), anthracene (3x + 4), phenanthrene (x^2 + 5x + 5), triphenylene (x^3 + 6x^2 + 13x + 9), pyrene (x^2 + 6x + 6) and coronene (2x^3 + 15x^2 + 32x + 20). They agree with the values that the search notes report from the literature. We did not read the papers that contain these values.

`verify.py` uses three methods. They agree.

1. A transfer method over the vertices of the graph. A state is the set of covered vertices.
2. A count without memory, for the small systems only.
3. For the coefficients 25, 26 and 27: a list of all sets S of pairwise disjoint hexagons, and for each set the number of perfect matchings of the other vertices as a determinant. For a hexagonal system this number is the absolute value of the determinant of the biadjacency matrix.

Data from the search that is not in this repository and that was not checked again:

- The search program that found C52 used a different method: for a cata-condensed system without three hexagons in a line, the sextet polynomial is the independence polynomial of the tree of hexagons, and χ(H, x) = σ(H, x + 1). The search notes say that this program and a second program agree on all 28 coefficients.
- The search notes say that larger systems of the same kind have a larger gap. The tree of hexagons of C52 has a root with three arms. Each arm is a path with 1 vertex, then two paths with 4 vertices, and each of these ends in two paths with 2 vertices. The notes report systems for the lengths 6 and 8 in place of 4. This repository contains no data for them.
- We do not know if C52 is the smallest counterexample.

## How to build

Lean `v4.36.0` and Mathlib `v4.36.0`.

```
cd lean && lake exe cache get && lake build && lake env lean Audit.lean
```

The numbers of this paragraph come from one build log that is not in the repository. On our machine the full build of the library took 415 seconds of wall time on 16 shared efficiency cores, after Mathlib was present. The maximum resident memory of the build was approximately 5.0 GB. The files `Lower1.lean` to `Lower6.lean` took 49 to 67 seconds each, `Witness.lean` took 58 seconds and `Main.lean` took 35 seconds.

The finite facts in `Witness.lean` are facts about lists, not about finite sets. A first version with facts about finite sets needed more than 8 GB of memory.

`lean/tools/gen.py` writes `Challenge.lean`, `ClarCovering/Defs.lean`, `ClarCovering/Data.lean` and `ClarCovering/Lower1.lean` to `Lower6.lean`. `Challenge.lean` and `Defs.lean` come from one text. The script also checks that each theorem statement of `Challenge.lean` occurs word for word in a proof file. `lean/tools/data.py` calculates the data.

`python3 verify.py` uses only the standard library. Its last line is `RESULT: all checks passed`.

## Not verified

- Lean does not check the data in the section "Computed data that Lean does not check".
- Lean does not prove c(C52, 26) = 201 or c(C52, 25) = 62832. Lean proves the bounds c(C52, 26) ≤ 201 and c(C52, 25) ≥ 57957.
- The equivalence of `IsHexagonalSystem` and `IsClarCover` with the definitions of the paper is not formalized. A person must read the definitions to accept the translation.
- No infinite family of counterexamples is proved.
- We read the arXiv version of the paper only. We did not read the journal version.
- The comparator tool did not run on our computer. It runs in the workflow `.github/workflows/palomar-preflight.yml` on GitHub. The workflow also checks `lean/formalization.yaml`.
- The authors of the paper did not confirm the counterexample. Nobody contacted them.
- No person checked the Lean proofs line by line. AI agents wrote them. See `lean/formalization.yaml`.

## Prior work

As far as we know, the counterexample is new. We found no earlier statement that this conjecture is false.

A related result exists. On 2026-11-29 the GitHub user xor2k opened the pull requests 81538 (statement, merged at 15:54 UTC) and 81549 (proof, open at 18:30 UTC) in the repository `lefttosolve2/open-math-agents`. They disprove Conjecture 4.1 of the same paper: the sextet polynomial of a hexagonal system has log-concave coefficients. Their counterexample has 42 hexagons. The pull requests do not mention the Clar covering polynomial. This repository is about a different conjecture (the third conjecture of the same section) and a different system. The Lean statement and the Lean proof of this repository are adapted from those pull requests. See "Licence and credit".

The independence polynomial of a tree is not always log-concave (O. Kadrawi, V. E. Levit, arXiv:2305.01784, and later papers). The counterexample of this repository is related: the tree of hexagons of C52 has an independence polynomial σ such that σ(x + 1) is not log-concave. We found no paper that draws the consequence for Clar covering polynomials.

These searches ran on 2026-11-29.

- Semantic Scholar list of the works that cite arXiv:1912.03680 (9 entries, 17:13 UTC). The titles are about Jacobsthal sequences, forcing polynomials of pyrene chains, spanning trees of periodic graphs (2 entries), Tutte polynomials (2 entries), generating functions, Turán expressions, and "On the unimodality of Zhang-Zhang polynomials of parallelogram chains". No title is about a counterexample.
- Semantic Scholar list of the works that cite arXiv:2303.14671 (6 entries). No title is about Clar covering polynomials.
- arXiv API: the latest version of arXiv:1912.03680 is v2 (2019-12-10). The latest version of arXiv:2303.14671 is v2 (2024-06-16). We searched its TeX source for "still open" and "Clar cover".
- GitHub code search for "1912.03680", "Clar covering polynomial" and "Zhang-Zhang polynomial" (17:14 UTC). No result.
- GitHub search of pull requests for "Clar covering polynomial" (no result), "Clar covering" (10 results, not related), "Zhang-Zhang polynomial" (1 result, not related) and "1912.03680" (the pull requests 81538 and 81549). GitHub search of repositories for the same four phrases. No result.
- Pull requests of `lefttosolve2/open-math-agents`, all states (17:13 UTC, and again at 18:30 UTC): "1912.03680" (81538 and 81549 only), "Clar" (no result), "sextet" (81538 and 81549 only), "hexagonal system" (81538, 81549 and three pull requests that are not related), "2303.14671" (no result), "log-concave" and "Zhang-Zhang" (results on other problems).
- The statement file and the proof file of the pull requests 81538 and 81549 were read. They contain no statement on Clar covering polynomials.
- Pull requests of `the-omega-institute/trureturing` for "1912.03680" and "Clar covering". No result.
- Two local lists of the files of these two repositories. No file name contains 1912.03680, "sextet", "zhang-zhang" or "clar" as a word.
- The full Palomar registry (1594 entries, state of the morning of 2026-11-29) for "Clar cover", "sextet", "hexagonal system", "benzenoid", "Zhang-Zhang" and "1912.03680". No result. The list of recent entries (`recent.json`). No result.
- The earlier search notes report more searches (arXiv API for "Clar covering polynomial", "Zhang-Zhang polynomial", "sextet polynomial" and "cube polynomial", and the 24 works that cite arXiv:2305.01784). These were not repeated.

Limits of the searches.

- An AI agent did the searches. It read the titles of the citing works. It did not read the citing papers in full.
- The citing work "On the unimodality of Zhang-Zhang polynomials of parallelogram chains" (Discrete Applied Mathematics, 2025, DOI 10.1016/j.dam.2025.05.007) was not read. Its title is about the unimodal conjecture for one family.
- Google Scholar, MathSciNet and zbMATH were not searched.
- GitHub code search does not index all branches of pull requests.

## Licence and credit

The licence of this repository is MIT (file `LICENSE`), with Apache-2.0 for the parts that are copied or adapted from the repository `lefttosolve2/open-math-agents`. The text of the Apache License 2.0 is in `LICENSES/Apache-2.0.txt`.

The Lean statement and the Lean proof of this repository are adapted from two files of the GitHub user xor2k in that repository (licence Apache-2.0):

- the statement file `statements/arxiv-1912.03680.lean` of pull request 81538 (https://github.com/lefttosolve2/open-math-agents/pull/81538),
- the proof file `proofs/arxiv-1912.03680.lean` of pull request 81549 (https://github.com/lefttosolve2/open-math-agents/pull/81549).

Those files disprove Conjecture 4.1 of the same paper (sextet polynomials) with a system of 42 hexagons. The agent that wrote this repository read the statement file in full. It read the first 220 lines of the proof file and the list of the declarations of the proof file. Then it wrote the files of this repository. The Lean proofs of this repository were not written independently.

The inventory below compares commit 4344213 with the two files. A line counts if it has more than 12 characters after the removal of extra spaces.

Statement (`lean/Challenge.lean` and `lean/ClarCovering/Defs.lean`, 10 definitions):

- Copied without change (6): the Lean code of `unitVec`, `cellDir`, `corners`, `verts`, `dedges`, `IsHexagonalSystem`. The docstrings of `unitVec`, `cellDir`, `corners` and `verts` are copied (one has a small change). 14 lines are identical to lines of the statement file.
- Adapted (3): `IsClarCover` from `IsResonant`, `clarCount` from `s`, `ClarLogConcaveConjecture` from `main`. The header list "How this file states the definitions" follows the list "Reading choices" of the statement file, and some sentences are paraphrases.
- New (1): `C52`. The 10 theorem statements about `C52` and about the conjecture are new. The treatment of a Clar cover as a pair (S, M) with a perfect matching M is new.

`lean/ClarCovering/General.lean` (16 declarations, 45 of 281 lines identical to lines of the proof file):

- Adapted (8): `cover_of_kekule` from `resonant_of_matching`, `incB` from `sortedB`, `incB_nodup` from `sortedB_pairwise`, `enumParts` from `enum`, `card_le_length_parts` from `card_le_parts`, `enumParts_complete` from `enum_complete`, `clarSet_finite` from `finiteA`, `length_le_clarCount` from `lower`. `incB` and `incB_nodup` are almost copies.
- New (8): `mem_verts`, `dedges_fst_mem`, `restrictK`, `matchings`, `pmCount`, `encard_exists_mem_le`, `matchings_empty`, `pmCount_sound`.

`lean/ClarCovering/Witness.lean` (84 declarations, 47 of 413 lines identical to lines of the proof file, and 26 of these 47 lines are the line `decide +kernel`):

- Adapted (27). With the same name (20): `cellAt`, `K0`, `maskSet`, `setOf`, `goodB`, `mem_maskSet`, `good_spec`, `setOf_inj`, `cellAt_mem`, `cellAt_inj`, `reach`, `hex0`, `factCentre`, `factEuler`, `factPar`, `factD`, `factK1`, `factK2`, `factK3`, `factK4`. With a new name (7): `adjB` from `compatB`, `mem_C52` from `mem_H0`, `factK5` from the fourth condition on `K0`, `factP1` from `factParts2`, `factP2` from `factParts1`, `lower_bound` from `lower`, `upper_bound` from `upper`.
- New (57): the facts about lists and the lemmas that derive the facts about finite sets from them, the table of vertices with `nbF` and `restL`, the bound for perfect matchings in `upper_bound`, and `chunkB`, `GoodList`, `chunk_spec`, `good_append`.

`lean/ClarCovering/Data.lean` (42 declarations):

- Adapted (5): the names and the roles of the lists `cellL`, `parL`, `nbrL`, `partsL`, `kL`. Their content is new.
- New (37): `top27`, and `vtab` with the 35 short lists that form `kL` and `vtab`.

`lean/ClarCovering/Lower1.lean` to `Lower6.lean`: the layout (short lists of bit masks, one kernel check for each list) is adapted from the lists `c20_0` to `c20_32` and the theorems `factGood20_0` to `factGood20_32` of the proof file. The 57957 bit masks are new. The only lines that are identical to lines of the proof file are the lines `decide +kernel`.

`lean/ClarCovering/Main.lean` (22 declarations): the plan of the proof is adapted. Adapted (1): `lowerAll` from `L20`. New (21): the other declarations. All theorem statements are new. The only identical lines are 5 lines `decide +kernel`.

New files: `verify.py`, `lean/tools/gen.py`, `lean/tools/data.py`, `lean/Audit.lean`, this README.

Limits of the inventory:

- The count of identical lines is a lower bound for the similarity. A line with a changed name is not counted.
- The split between "adapted" and "new" for single declarations was made by the agent that wrote the files. A declaration that is marked "new" can still use an idea of the proof file.
- The counterexample itself is not adapted. The tree of hexagons is different, and the search for it was a separate work.
