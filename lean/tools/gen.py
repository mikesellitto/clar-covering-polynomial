#!/usr/bin/env python3
"""Make Challenge.lean, ClarCovering/Defs.lean, ClarCovering/Data.lean and the files
ClarCovering/Lower1.lean, ClarCovering/Lower2.lean, ...

The definitions are written one time here. Thus Challenge.lean and Defs.lean have the same text.
The script also checks that each theorem statement occurs word for word in the proof files.
Usage: python3 tools/gen.py   (run in the directory lean/)"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import data as D  # noqa: E402

here = pathlib.Path(__file__).resolve().parent.parent


def pt(p):
    return '(%d, %d)' % p


def wrap(items, indent='  ', width=98):
    lines = []
    cur = indent
    for k, it in enumerate(items):
        piece = it + (',' if k + 1 < len(items) else '')
        if len(cur) + len(piece) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = indent
        cur += piece + ' '
    lines.append(cur.rstrip())
    return '\n'.join(lines)


HEAD = r'''/-!
# A counterexample to the log-concavity conjecture of Li, Liu and Wang for Clar covering polynomials

Source: Guanru Li, Lily Li Liu, Yi Wang, "Analytic properties of sextet polynomials of hexagonal
systems", arXiv:1912.03680v2. Semantic Scholar gives the journal version as J. Math. Chem. (2021),
DOI 10.1007/s10910-021-01213-x. We read the arXiv version only.

The paper gives these definitions (Section 1, Section 2 and Section 4).

> A benzenoid system or hexagonal system is a finite connected plane graph without cut vertices in
> which every interior face is bounded by a regular hexagon of side length 1.

> Let H be a hexagonal system with at least one Kekulé structure (or perfect matching in graph
> theory). A Clar cover of H is a spanning subgraph of H each (connected) component of which is
> either a hexagon or an edge. A resonant pattern of H is a set of hexagons of a Clar cover of H.
> The Clar number C(H) of H is the maximum number of hexagons in a resonant pattern of H.

> Let a_0, a_1, …, a_n be a finite sequence of nonnegative numbers. […] We say that the sequence
> is log-concave if a_{k−1} a_{k+1} ≤ a_k^2 for 0 < k < n […]

> In 1996, H. Zhang and F. Zhang [ZZ96a] introduced the concept of Clar covering polynomial
> χ(H, x) of a hexagonal system H: χ(H, x) = ∑_{k=0}^{C(H)} c(H, k) x^k, where c(H, k) denote the
> number of Clar covers of H having precisely k hexagons.

The conjecture is this. It is the third conjecture of Section 4 of the arXiv version. Its TeX
label is `ccp-lc`. The arXiv version gives it the number 4.3.

> Numerical results suggest the following log-concave conjecture.
> Conjecture. The Clar covering polynomial of a hexagonal system has log-concave coefficients.

This file gives a counterexample. The counterexample is the set `C52` of 52 hexagons. Lean proves
`c(C52, 27) = 1`, `c(C52, 26) ≤ 201` and `c(C52, 25) ≥ 57957`. Thus
`c(C52, 26)^2 < c(C52, 25) c(C52, 27)`. The Clar number of `C52` is at least 27, because
`c(C52, 27) = 1`. Thus the index `k = 26` satisfies `0 < k < C(C52)`. A program outside Lean
finds that the Clar number is 27. Lean does not prove this.

Credit and licence. The licence of this file is MIT, with Apache-2.0 for the parts that come from
the file `statements/arxiv-1912.03680.lean` of pull request 81538 of the repository
lefttosolve2/open-math-agents (author: GitHub user xor2k, licence Apache-2.0,
https://github.com/lefttosolve2/open-math-agents/pull/81538). That file states Conjecture 4.1 of
the same paper (sextet polynomials). These parts come from that file:

* The Lean code of the six definitions `unitVec`, `cellDir`, `corners`, `verts`, `dedges` and
  `IsHexagonalSystem` is copied without change. The docstrings of `unitVec`, `cellDir`, `corners`
  and `verts` are copied (one has a small change). The docstrings of `dedges` and
  `IsHexagonalSystem` are written again.
* `IsClarCover` is adapted from the definition `IsResonant` of that file. `clarCount` is adapted
  from the definition `s`. `ClarLogConcaveConjecture` is adapted from the statement `main`.
* The list "How this file states the definitions" follows the list "Reading choices" of that
  file. Some sentences are paraphrases of sentences of that list.
* The set `C52`, the theorem statements about `C52` and the treatment of Clar covers as pairs
  `(S, M)` are new.

How this file states the definitions.

* The points of the triangular lattice are the pairs in `ℤ × ℤ`. The basis vectors have an angle of
  60 degrees. The six unit vectors are the elements of `unitVec`. A point `(a, b)` with `3 ∣ a - b`
  is the centre of a hexagon. Each other point is a vertex of the hexagonal lattice. The hexagon
  with the centre `c` has the six corners `c + d` with `d ∈ unitVec`. Two hexagons share an edge if
  and only if the difference of the centres is an element of `cellDir`. Two different hexagons that
  do not share an edge have no common corner.
* A hexagonal system is given by the finite set `H` of the centres of its hexagons. The graph of
  `H` has the corners of the hexagons of `H` as vertices and the sides of the hexagons of `H` as
  edges. `verts H` is the set of vertices. `dedges H` holds each edge in the two directions.
* `IsHexagonalSystem H` is the conjunction of four conditions. `H` is not empty. Each element of
  `H` is a centre. `H` is connected by steps between hexagons that share an edge. The equation
  `2 * V + 2 * h = card (dedges H) + 2` holds. The last condition is the Euler formula
  `V - E + h = 1`. We read it as follows: each bounded face of the graph is a hexagon of `H`, and
  thus the union of the hexagons has no hole. We also read the four conditions as a description
  of the hexagonal systems of the paper. Lean checks the four conditions for `C52`. Lean does not
  prove that the four conditions are equivalent to the definition of the paper. This reading is
  not formalized.
* `IsClarCover H S M` says that the pair `(S, M)` is a Clar cover of `H`. `S` is the set of the
  hexagon components. The hexagons of `S` are pairwise disjoint. `M` is the set of the edge
  components. `M` holds each of its edges in the two directions. `M` is a perfect matching of the
  graph that remains after the removal of the vertices of the hexagons of `S`. A hexagon component
  of a Clar cover is a cycle of length 6 of the graph. Each cycle of length 6 of the hexagonal
  lattice bounds a hexagon. This hexagon is an element of `H`, because the system has no hole. Lean
  does not prove this last argument.
* `clarCount H k` is the number `c(H, k)` of the paper.
* `ClarLogConcaveConjecture` is the conjecture. The inequality is
  `c(H, k) c(H, k + 2) ≤ c(H, k + 1)^2` for all `k ≥ 0`. For `k + 2 > C(H)` the inequality is
  true, because `c(H, k + 2) = 0`. The paper defines Clar covers for a hexagonal system with at
  least one Kekulé structure. Thus the Lean statement has the hypothesis `0 < clarCount H 0`.
  The number `clarCount H 0` is the number of Kekulé structures.
-/
'''

C52_ITEMS = wrap([pt(c) for c in D.CELLS], indent='   ')

DEFS = r'''namespace ClarCovering

/-- The six unit vectors of the triangular lattice `ℤ × ℤ`. -/
def unitVec : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

/-- The six differences between the centres of two hexagons that share an edge. -/
def cellDir : Finset (ℤ × ℤ) := {(2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2)}

/-- The six corners of the hexagon with the centre `c`. -/
def corners (c : ℤ × ℤ) : Finset (ℤ × ℤ) := unitVec.image fun d => c + d

/-- The vertices of the graph of the set `H` of hexagons. -/
def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := H.biUnion corners

/-- The edges of the graph of `H`. Each edge occurs in the two directions. An edge joins two
corners of one hexagon of `H` that differ by a unit vector. -/
def dedges (H : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  H.biUnion fun c => (corners c ×ˢ corners c).filter fun p => p.2 - p.1 ∈ unitVec

/-- Four conditions on the set `H` of centres: `H` is not empty, each element is a centre, `H` is
connected by steps between hexagons that share an edge, and `2 * V + 2 * h = card (dedges H) + 2`.
This file uses the four conditions as the Lean form of "hexagonal system". The equivalence with
the definition of the paper is not formalized. -/
def IsHexagonalSystem (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (∀ c ∈ H, (3 : ℤ) ∣ c.1 - c.2) ∧
    (∀ c ∈ H, ∀ d ∈ H, Relation.ReflTransGen (fun x y => y ∈ H ∧ y - x ∈ cellDir) c d) ∧
    2 * (verts H).card + 2 * H.card = (dedges H).card + 2

/-- The pair `(S, M)` is a Clar cover of `H`. `S` is a set of pairwise disjoint hexagons of `H`.
`M` is a set of edges of `H`, and `M` holds each of its edges in the two directions. No edge of `M`
meets a hexagon of `S`. Each vertex outside the hexagons of `S` is the start of exactly one
directed edge of `M`. -/
def IsClarCover (H S : Finset (ℤ × ℤ)) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  S ⊆ H ∧ (∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (corners c) (corners d)) ∧
    M ⊆ dedges H ∧ (∀ e ∈ M, (e.2, e.1) ∈ M) ∧ (∀ e ∈ M, e.1 ∉ verts S) ∧
    ∀ v ∈ verts H, v ∉ verts S → ∃! e, e ∈ M ∧ e.1 = v

/-- `clarCount H k` is `c(H, k)`: the number of Clar covers of `H` with exactly `k` hexagons. -/
noncomputable def clarCount (H : Finset (ℤ × ℤ)) (k : ℕ) : ℕ :=
  Set.ncard {p : Finset (ℤ × ℤ) × Finset ((ℤ × ℤ) × (ℤ × ℤ)) |
    IsClarCover H p.1 p.2 ∧ p.1.card = k}

/-- The conjecture: the Clar covering polynomial of a hexagonal system has log-concave
coefficients. The Lean statement has the hypothesis that `H` has a Kekulé structure. -/
def ClarLogConcaveConjecture : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsHexagonalSystem H → 0 < clarCount H 0 →
    ∀ k : ℕ, clarCount H k * clarCount H (k + 2) ≤ clarCount H (k + 1) ^ 2

/-- The centres of the 52 hexagons of the counterexample. -/
def C52 : Finset (ℤ × ℤ) :=
  {''' + C52_ITEMS.lstrip() + r'''}

end ClarCovering
'''

# (file with the proof, statement)
STMTS = [
('Main', r'''/-- `C52` has 52 hexagons. -/
theorem C52_card : C52.card = 52'''),
('Main', r'''/-- The graph of `C52` has 210 vertices. -/
theorem C52_verts_card : (verts C52).card = 210'''),
('Main', r'''/-- The graph of `C52` has 261 edges. Each edge occurs in the two directions. -/
theorem C52_dedges_card : (dedges C52).card = 522'''),
('Main', r'''/-- `C52` is a hexagonal system. -/
theorem C52_isHexagonalSystem : IsHexagonalSystem C52'''),
('Main', r'''/-- `C52` has a Kekulé structure. -/
theorem clarCount_C52_zero_pos : 0 < clarCount C52 0'''),
('Main', r'''/-- `c(C52, 27) = 1`. -/
theorem clarCount_C52_27 : clarCount C52 27 = 1'''),
('Main', r'''/-- `c(C52, 26) ≤ 201`. -/
theorem clarCount_C52_26_le : clarCount C52 26 ≤ 201'''),
('Main', r'''/-- `c(C52, 25) ≥ 57957`. -/
theorem le_clarCount_C52_25 : 57957 ≤ clarCount C52 25'''),
('Main', r'''/-- The coefficients of the Clar covering polynomial of `C52` are not log-concave at the
index 26. -/
theorem C52_not_logConcave : clarCount C52 26 ^ 2 < clarCount C52 25 * clarCount C52 27'''),
('Main', r'''/-- **The log-concave conjecture for Clar covering polynomials is false.** -/
theorem clarLogConcaveConjecture_false : ¬ ClarLogConcaveConjecture'''),
]

pre = 'module\n\npublic import Mathlib\n\n' + HEAD + '\n@[expose] public section\n\n' + DEFS
(here / 'Challenge.lean').write_text(
    pre + '\nnamespace ClarCovering\n\n' +
    ''.join(s + ' := by\n  sorry\n\n' for _, s in STMTS) + 'end ClarCovering\n\nend\n')
(here / 'ClarCovering' / 'Defs.lean').write_text(pre + '\nend\n')

# Data.lean
def chunked(name, typ, items, size, doc):
    """A long list as a concatenation of short lists. Short lists elaborate fast."""
    names = []
    out = ''
    for j in range(0, len(items), size):
        nm = '%s_%d' % (name, j // size)
        names.append(nm)
        out += 'def %s : %s :=\n  [%s]\n\n' % (
            nm, typ, wrap(items[j:j + size], indent='   ').lstrip())
    out += '%s\ndef %s : %s :=\n%s\n\n' % (
        doc, name, typ, wrap(names, indent='  ').replace(',', ' ++'))
    return out


edge = lambda e: '(%s, %s)' % (pt(e[0]), pt(e[1]))  # noqa: E731
nat_list = lambda l: '[' + ', '.join(map(str, l)) + ']'  # noqa: E731
vt = ['(%s, %s, [%s])' % (pt(v), nat_list(hx), ', '.join(pt(w) for w in nb))
      for v, hx, nb in zip(D.VERTS, D.VHEX, D.VNB)]
top27 = D.independent_sets(27)
assert len(top27) == 1
data = r'''module

public import ClarCovering.Defs

/-!
# Data of the counterexample

The script `tools/gen.py` writes this file. The theorems of `Witness.lean` check each property of
the data that the proofs use.

Credit and licence. The names and the roles of the lists `cellL`, `parL`, `nbrL`, `partsL` and
`kL` are adapted from the file `proofs/arxiv-1912.03680.lean` of pull request 81549 of
lefttosolve2/open-math-agents (author: GitHub user xor2k, licence Apache-2.0,
https://github.com/lefttosolve2/open-math-agents/pull/81549). The content of the lists is new.
The table `vtab` and the number `top27` are new. Licence of this file: MIT, with Apache-2.0 for
the adapted parts.
-/

@[expose] public section

namespace ClarCovering

/-- The centres of the 52 hexagons, in an order such that each hexagon after the first hexagon
shares an edge with an earlier hexagon. The index of a hexagon is its position in this list. -/
def cellL : List (ℤ × ℤ) :=
  [''' + wrap([pt(c) for c in D.CELLS], indent='   ').lstrip() + r''']

/-- For each index `i > 0`, an earlier hexagon that shares an edge with the hexagon `i`. -/
def parL : List ℕ :=
  ''' + nat_list(D.PARL) + r'''

/-- For each index `i`, the bit mask of the hexagons that share an edge with the hexagon `i`. -/
def nbrL : List ℕ :=
  [''' + wrap([str(x) for x in D.NBRL], indent='   ').lstrip() + r''']

/-- A partition of the 52 indices into 27 parts. Each part holds one hexagon or two hexagons that
share an edge. -/
def partsL : List (List ℕ) :=
  [''' + wrap([nat_list(p) for p in D.PARTS], indent='   ').lstrip() + r''']

''' + chunked('kL', 'List ((ℤ × ℤ) × (ℤ × ℤ))', [edge(e) for e in D.KL], 15, '''/-- A Kekulé structure of `C52` in which each hexagon is alternating. Each edge occurs in the two
directions. -/''') + chunked('vtab', 'List ((ℤ × ℤ) × List ℕ × List (ℤ × ℤ))', vt, 10, '''/-- The table of the 210 vertices. An entry holds a vertex, the indices of the hexagons that
contain the vertex, and the neighbours of the vertex in the graph of `C52`. -/''') + r'''/-- The bit mask of the one set of 27 pairwise disjoint hexagons. -/
def top27 : ℕ := ''' + str(top27[0]) + r'''

end ClarCovering

end
'''
(here / 'ClarCovering' / 'Data.lean').write_text(data)

# Lower files: the masks of all sets of 25 pairwise disjoint hexagons.
masks = D.independent_sets(25)
assert len(masks) == 57957 and masks == sorted(set(masks))
SUB = 250
PER_FILE = 40
subs = [masks[i:i + SUB] for i in range(0, len(masks), SUB)]
# The list number j holds the bit masks m with BOUNDS[j] <= m < BOUNDS[j + 1].
BOUNDS = [0] + [s[0] for s in subs[1:]] + [2 ** 52]
nfiles = (len(subs) + PER_FILE - 1) // PER_FILE
FILE_INFO = []
for f in range(nfiles):
    part = subs[f * PER_FILE:(f + 1) * PER_FILE]
    names = []
    body = ''
    for j, s in enumerate(part):
        g = f * PER_FILE + j
        name = 'm25_%d_%d' % (f + 1, j)
        names.append(name)
        body += 'def %s : List ℕ :=\n  [%s]\n\n' % (name, wrap([str(m) for m in s], indent='   ').lstrip())
        body += ('theorem %s_good :\n    chunkB 25 %d %d %s = true ∧ %s.length = %d := by\n'
                 '  decide +kernel\n\n' % (name, BOUNDS[g], BOUNDS[g + 1], name, name, len(s)))
    lo, hi = BOUNDS[f * PER_FILE], BOUNDS[f * PER_FILE + len(part)]
    total = sum(len(s) for s in part)
    FILE_INFO.append((lo, hi, total))
    imp = 'ClarCovering.Witness' if f == 0 else 'ClarCovering.Lower%d' % f
    text = ('module\n\npublic import ' + imp + '\n\n/-!\n# Sets of 25 pairwise disjoint '
            'hexagons, part %d of %d\n\nThe script `tools/gen.py` writes this file. Each number is '
            'the bit mask of a set of 25 pairwise\ndisjoint hexagons of `C52`. The kernel checks '
            'each short list with the function `chunkB`. Each file\nimports the file before it. '
            'Thus the files are built one after the other, and the memory use\nstays small.\n\n'
            'Credit and licence. The layout (short lists of bit masks, one kernel check for each '
            'list) is\nadapted from the file `proofs/arxiv-1912.03680.lean` of pull request 81549 '
            'of\nlefttosolve2/open-math-agents (author: GitHub user xor2k, licence Apache-2.0). '
            'The bit masks are new.\nLicence of this file: MIT, with Apache-2.0 for the adapted '
            'parts.\n-/\n\n'
            '@[expose] public section\n\nnamespace ClarCovering\n\n' % (f + 1, nfiles)) + body
    text += '/-- The bit masks of part %d. -/\ndef lower%d : List ℕ :=\n%s\n\n' % (
        f + 1, f + 1, wrap(names, indent='  ').replace(',', ' ++'))
    text += 'theorem lower%d_good : GoodList 25 %d %d lower%d := by\n' % (f + 1, lo, hi, f + 1)
    text += '  have h := chunk_spec %s_good.1\n' % names[0]
    for n in names[1:]:
        text += '  have h := good_append h (chunk_spec %s_good.1)\n' % n
    text += '  exact h\n\n'
    text += ('theorem lower%d_length : lower%d.length = %d := by\n  simp only [lower%d, '
             'List.length_append, Nat.reduceAdd,\n%s]\n\nend ClarCovering\n\nend\n'
             % (f + 1, f + 1, total, f + 1,
                wrap([n + '_good.2' for n in names], indent='    ')))
    (here / 'ClarCovering' / ('Lower%d.lean' % (f + 1))).write_text(text)
print('lower files', nfiles, 'masks', len(masks))

missing = []
for f, s in STMTS:
    p = here / 'ClarCovering' / (f + '.lean')
    text = p.read_text() if p.exists() else ''
    if s + ' := by' not in text:
        missing.append((f, s.splitlines()[-1]))
if missing:
    for m in missing:
        print('MISSING', m)
    raise SystemExit(1)
print('ok')
