module

public import ClarCovering.General
public import ClarCovering.Data

/-!
# Properties of the counterexample `C52`

The kernel checks each finite fact of this file with `decide +kernel`.

Credit and licence. The structure of this file is adapted from the file
`proofs/arxiv-1912.03680.lean` of pull request 81549 of lefttosolve2/open-math-agents (author:
GitHub user xor2k, licence Apache-2.0, https://github.com/lefttosolve2/open-math-agents/pull/81549).
That file disproves Conjecture 4.1 of the same paper with a system of 42 hexagons. These 27
declarations have a counterpart in that file and are adapted from it:

* with the same name: `cellAt`, `K0`, `maskSet`, `setOf`, `goodB`, `mem_maskSet`, `good_spec`,
  `setOf_inj`, `cellAt_mem`, `cellAt_inj`, `reach`, `hex0`, `factCentre`, `factEuler`, `factPar`,
  `factD`, `factK1`, `factK2`, `factK3`, `factK4`,
* with a new name: `adjB` (from `compatB`), `mem_C52` (from `mem_H0`), `factK5` (from the fourth
  condition on `K0`), `factP1` (from `factParts2`), `factP2` (from `factParts1`), `lower_bound`
  (from `lower`), `upper_bound` (from `upper`).

A comparison of commit 4344213 (before this note was added) gave this result: of the 413 lines
of this file with more than 12 characters, 47 lines are identical to lines of that file. 26 of these 47 lines are the line `decide +kernel`. The other 57 declarations are new.
The new parts are: the facts about lists (`fCells` to `fP1`) and the lemmas that derive the
facts about finite sets from them, the table of vertices with `nbF` and `restL`, the bound for
perfect matchings in `upper_bound`, and `chunkB`, `GoodList`, `chunk_spec`, `good_append`.

Licence of this file: MIT, with Apache-2.0 for the adapted parts.
-/

@[expose] public section

set_option maxRecDepth 10000

namespace ClarCovering

open Finset

/-- The centre of the hexagon with the index `i`. -/
def cellAt (i : ℕ) : ℤ × ℤ := cellL.getD i (0, 0)

/-- The Kekulé structure of `C52` as a set. -/
def K0 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := kL.toFinset

/-- The hexagons `i` and `j` share an edge. -/
def adjB (i j : ℕ) : Bool := (nbrL.getD i 0).testBit j

/-- The neighbours of the vertex `v` in the graph of `C52`, from the table. -/
def nbF (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  ((vtab.find? fun t => decide (t.1 = v)).map fun t => t.2.2).getD []

/-- The elements of `unitVec` as a list. -/
def unitL : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The elements of `cellDir` as a list. -/
def dirL : List (ℤ × ℤ) := [(2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2)]

/-- The vertices of the table. -/
def vertsL : List (ℤ × ℤ) := vtab.map fun t => t.1

/-- The directed edges of the table. -/
def edgesL : List ((ℤ × ℤ) × (ℤ × ℤ)) := vtab.flatMap fun t => t.2.2.map fun w => (t.1, w)

/-! ## Finite facts about lists

The kernel checks these facts. They contain no finite set. This keeps the memory use small. -/

theorem C52_eq : C52 = (range 52).image cellAt := by decide +kernel

theorem fCells : ∀ i ∈ List.range 52, ∀ j ∈ List.range 52, cellAt i = cellAt j → i = j := by
  decide +kernel

theorem fCentre : ∀ i ∈ List.range 52, (3 : ℤ) ∣ (cellAt i).1 - (cellAt i).2 := by
  decide +kernel

theorem fPar : ∀ i ∈ List.range 52, i ≠ 0 →
    parL.getD i 0 < i ∧ cellAt i - cellAt (parL.getD i 0) ∈ dirL ∧
      cellAt (parL.getD i 0) - cellAt i ∈ dirL := by
  decide +kernel

theorem fD0 : ∀ i ∈ List.range' 0 13, ∀ j ∈ List.range 52, i ≠ j →
    ((∀ d ∈ unitL, cellAt i + d - cellAt j ∉ unitL) ↔ adjB i j = false) := by
  decide +kernel

theorem fD1 : ∀ i ∈ List.range' 13 13, ∀ j ∈ List.range 52, i ≠ j →
    ((∀ d ∈ unitL, cellAt i + d - cellAt j ∉ unitL) ↔ adjB i j = false) := by
  decide +kernel

theorem fD2 : ∀ i ∈ List.range' 26 13, ∀ j ∈ List.range 52, i ≠ j →
    ((∀ d ∈ unitL, cellAt i + d - cellAt j ∉ unitL) ↔ adjB i j = false) := by
  decide +kernel

theorem fD3 : ∀ i ∈ List.range' 39 13, ∀ j ∈ List.range 52, i ≠ j →
    ((∀ d ∈ unitL, cellAt i + d - cellAt j ∉ unitL) ↔ adjB i j = false) := by
  decide +kernel

theorem fVsub : ∀ i ∈ List.range 52, ∀ d ∈ unitL, cellAt i + d ∈ vertsL := by
  decide +kernel

theorem fV2a : ∀ t ∈ vtab.take 105, ∀ i ∈ List.range 52,
    (t.1 - cellAt i ∈ unitL ↔ i ∈ t.2.1) := by
  decide +kernel

theorem fV2b : ∀ t ∈ vtab.drop 105, ∀ i ∈ List.range 52,
    (t.1 - cellAt i ∈ unitL ↔ i ∈ t.2.1) := by
  decide +kernel

theorem fVne : ∀ t ∈ vtab, ∃ i ∈ t.2.1, i < 52 := by
  decide +kernel

theorem fVnodup : vertsL.Nodup := by
  decide +kernel

theorem fEsub : ∀ i ∈ List.range 52, ∀ d1 ∈ unitL, ∀ d2 ∈ unitL, d2 - d1 ∈ unitL →
    cellAt i + d2 ∈ nbF (cellAt i + d1) := by
  decide +kernel

theorem fEsup : ∀ t ∈ vtab, ∀ w ∈ t.2.2,
    w - t.1 ∈ unitL ∧ ∃ i ∈ t.2.1, i < 52 ∧ w - cellAt i ∈ unitL := by
  decide +kernel

theorem fNbNodup : ∀ t ∈ vtab, t.2.2.Nodup := by
  decide +kernel

theorem fElength : edgesL.length = 522 := by
  decide +kernel

theorem fK1 : ∀ e ∈ kL, e.2 ∈ nbF e.1 := by
  decide +kernel

theorem fK2 : ∀ e ∈ kL, (e.2, e.1) ∈ kL := by
  decide +kernel

theorem fK3 : ∀ t ∈ vtab, ∃ e ∈ kL, e.1 = t.1 := by
  decide +kernel

theorem fK4 : ∀ e ∈ kL, ∀ e' ∈ kL, e.1 = e'.1 → e = e' := by
  decide +kernel

theorem fK5 : ∀ i ∈ List.range 52, ∀ e ∈ kL, e.1 - cellAt i ∈ unitL → e.2 - cellAt i ∈ unitL := by
  decide +kernel

theorem fP1 : ∀ i ∈ List.range 52, ∃ p ∈ partsL, i ∈ p := by
  decide +kernel

theorem factP2 : ∀ p ∈ partsL, ∀ x ∈ p, ∀ y ∈ p, x ≠ y → adjB x y = true := by
  decide +kernel

theorem factP3 : partsL.length = 27 := by
  decide +kernel

theorem factV4 : ∀ t ∈ vtab, t.1 ∉ t.2.2 := by
  decide +kernel

theorem factV5 : vtab.length = 210 := by
  decide +kernel

/-! ## From the facts about lists to facts about finite sets -/

theorem fD : ∀ i ∈ List.range 52, ∀ j ∈ List.range 52, i ≠ j →
    ((∀ d ∈ unitL, cellAt i + d - cellAt j ∉ unitL) ↔ adjB i j = false) := by
  intro i hi
  have h52 := List.mem_range.mp hi
  by_cases h1 : i < 13
  · exact fD0 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · by_cases h2 : i < 26
    · exact fD1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · by_cases h3 : i < 39
      · exact fD2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact fD3 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem fV2 : ∀ t ∈ vtab, ∀ i ∈ List.range 52, (t.1 - cellAt i ∈ unitL ↔ i ∈ t.2.1) := by
  intro t ht
  rw [← List.take_append_drop 105 vtab, List.mem_append] at ht
  rcases ht with ht | ht
  · exact fV2a t ht
  · exact fV2b t ht

theorem mem_unitVec {d : ℤ × ℤ} : d ∈ unitVec ↔ d ∈ unitL := by
  simp [unitVec, unitL]

theorem mem_cellDir {d : ℤ × ℤ} : d ∈ cellDir ↔ d ∈ dirL := by
  simp [cellDir, dirL]

theorem mem_corners {v c : ℤ × ℤ} : v ∈ corners c ↔ v - c ∈ unitL := by
  rw [← mem_unitVec, corners, mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa using hd
  · intro h
    exact ⟨v - c, h, by simp⟩

theorem mem_dedges {H : Finset (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ dedges H ↔ ∃ c ∈ H, e.1 ∈ corners c ∧ e.2 ∈ corners c ∧ e.2 - e.1 ∈ unitVec := by
  simp only [dedges, mem_biUnion, mem_filter, mem_product, and_assoc]

theorem cellAt_inj : ∀ i ∈ range 52, ∀ j ∈ range 52, cellAt i = cellAt j → i = j :=
  fun i hi j hj => fCells i (List.mem_range.mpr (mem_range.mp hi)) j
    (List.mem_range.mpr (mem_range.mp hj))

theorem cellAt_mem {i : ℕ} (hi : i < 52) : cellAt i ∈ C52 := by
  rw [C52_eq]
  exact mem_image_of_mem _ (mem_range.mpr hi)

theorem mem_C52 {c : ℤ × ℤ} (hc : c ∈ C52) : ∃ i, i < 52 ∧ cellAt i = c := by
  rw [C52_eq] at hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
  exact ⟨i, mem_range.mp hi, rfl⟩

theorem factCentre : ∀ c ∈ C52, (3 : ℤ) ∣ c.1 - c.2 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := mem_C52 hc
  exact fCentre i (List.mem_range.mpr hi)

theorem factPar : ∀ i ∈ range 52, i ≠ 0 →
    parL.getD i 0 < i ∧ cellAt i - cellAt (parL.getD i 0) ∈ cellDir ∧
      cellAt (parL.getD i 0) - cellAt i ∈ cellDir := by
  intro i hi h0
  obtain ⟨a, b, c⟩ := fPar i (List.mem_range.mpr (mem_range.mp hi)) h0
  exact ⟨a, mem_cellDir.mpr b, mem_cellDir.mpr c⟩

theorem disjoint_corners {c c' : ℤ × ℤ} :
    Disjoint (corners c) (corners c') ↔ ∀ d ∈ unitL, c + d - c' ∉ unitL := by
  rw [disjoint_left]
  constructor
  · intro h d hd h2
    exact h (mem_corners.mpr (by simpa using hd)) (mem_corners.mpr h2)
  · intro h v hv hv'
    apply h (v - c) (mem_corners.mp hv)
    simpa using mem_corners.mp hv'

theorem factD : ∀ i ∈ range 52, ∀ j ∈ range 52, i ≠ j →
    (Disjoint (corners (cellAt i)) (corners (cellAt j)) ↔ adjB i j = false) := by
  intro i hi j hj hij
  rw [disjoint_corners]
  exact fD i (List.mem_range.mpr (mem_range.mp hi)) j (List.mem_range.mpr (mem_range.mp hj)) hij

theorem mem_vtab_of_verts {v : ℤ × ℤ} (hv : v ∈ verts C52) : ∃ t ∈ vtab, t.1 = v := by
  obtain ⟨c, hc, hvc⟩ := mem_verts.mp hv
  obtain ⟨i, hi, rfl⟩ := mem_C52 hc
  have h1 := fVsub i (List.mem_range.mpr hi) (v - cellAt i) (mem_corners.mp hvc)
  rw [add_sub_cancel] at h1
  simpa [vertsL] using h1

theorem verts_of_mem_vtab {t : (ℤ × ℤ) × List ℕ × List (ℤ × ℤ)} (ht : t ∈ vtab) :
    t.1 ∈ verts C52 := by
  obtain ⟨i, hi, h52⟩ := fVne t ht
  exact mem_verts.mpr ⟨cellAt i, cellAt_mem h52,
    mem_corners.mpr ((fV2 t ht i (List.mem_range.mpr h52)).mpr hi)⟩

theorem factV1 : verts C52 = (vtab.map fun t => t.1).toFinset := by
  ext v
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · intro hv
    obtain ⟨t, ht, h⟩ := mem_vtab_of_verts hv
    exact ⟨t, ht, h⟩
  · rintro ⟨t, ht, rfl⟩
    exact verts_of_mem_vtab ht

theorem factV2 : ∀ t ∈ vtab, ∀ i ∈ range 52, (t.1 ∈ corners (cellAt i) ↔ i ∈ t.2.1) := by
  intro t ht i hi
  rw [mem_corners]
  exact fV2 t ht i (List.mem_range.mpr (mem_range.mp hi))

theorem factV3 : ∀ e ∈ dedges C52, e.2 ∈ nbF e.1 := by
  intro e he
  obtain ⟨c, hc, h1, h2, h3⟩ := mem_dedges.mp he
  obtain ⟨i, hi, rfl⟩ := mem_C52 hc
  have h4 := fEsub i (List.mem_range.mpr hi) (e.1 - cellAt i) (mem_corners.mp h1)
    (e.2 - cellAt i) (mem_corners.mp h2)
    (by rw [sub_sub_sub_cancel_right]; exact mem_unitVec.mp h3)
  rw [add_sub_cancel, add_sub_cancel] at h4
  exact h4

theorem mem_nbF {v w : ℤ × ℤ} (h : w ∈ nbF v) : ∃ t ∈ vtab, t.1 = v ∧ w ∈ t.2.2 := by
  unfold nbF at h
  cases hf : vtab.find? fun t => decide (t.1 = v) with
  | none => simp [hf] at h
  | some t =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [decide_eq_true_eq] at h2
    simp only [hf, Option.map_some, Option.getD_some] at h
    exact ⟨t, h1, h2, h⟩

theorem nbF_irrefl (v : ℤ × ℤ) : v ∉ nbF v := by
  intro h
  obtain ⟨t, ht, h1, h2⟩ := mem_nbF h
  exact factV4 t ht (h1 ▸ h2)

theorem dedges_of_table {t : (ℤ × ℤ) × List ℕ × List (ℤ × ℤ)} (ht : t ∈ vtab) {w : ℤ × ℤ}
    (hw : w ∈ t.2.2) : (t.1, w) ∈ dedges C52 := by
  obtain ⟨h1, i, hi, h52, h2⟩ := fEsup t ht w hw
  exact mem_dedges.mpr ⟨cellAt i, cellAt_mem h52,
    mem_corners.mpr ((fV2 t ht i (List.mem_range.mpr h52)).mpr hi), mem_corners.mpr h2,
    mem_unitVec.mpr h1⟩

theorem dedges_eq : dedges C52 = edgesL.toFinset := by
  ext e
  simp only [List.mem_toFinset, edgesL, List.mem_flatMap, List.mem_map]
  constructor
  · intro he
    obtain ⟨t, ht, h1, h2⟩ := mem_nbF (factV3 e he)
    exact ⟨t, ht, e.2, h2, by rw [h1]⟩
  · rintro ⟨t, ht, w, hw, rfl⟩
    exact dedges_of_table ht hw

theorem edgesL_nodup : edgesL.Nodup := by
  rw [edgesL, List.nodup_flatMap]
  refine ⟨fun t ht => (fNbNodup t ht).map fun a b h => (Prod.ext_iff.mp h).2, ?_⟩
  have h := fVnodup
  rw [vertsL, List.Nodup, List.pairwise_map] at h
  refine h.imp ?_
  intro a b hab x hxa hxb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hxa
  obtain ⟨_, _, h2⟩ := List.mem_map.mp hxb
  exact hab (Prod.ext_iff.mp h2).1.symm

theorem verts_card : (verts C52).card = 210 := by
  have h : (vtab.map fun t => t.1).Nodup := fVnodup
  rw [factV1, List.toFinset_card_of_nodup h, List.length_map, factV5]

theorem dedges_card : (dedges C52).card = 522 := by
  rw [dedges_eq, List.toFinset_card_of_nodup edgesL_nodup, fElength]

theorem card_C52 : C52.card = 52 := by
  rw [C52_eq, card_image_of_injOn, card_range]
  intro i hi j hj hij
  exact cellAt_inj i (mem_coe.mp hi) j (mem_coe.mp hj) hij

theorem factEuler : 2 * (verts C52).card + 2 * C52.card = (dedges C52).card + 2 := by
  rw [verts_card, dedges_card, card_C52]

theorem factK1 : K0 ⊆ dedges C52 := by
  intro e he
  obtain ⟨t, ht, h1, h2⟩ := mem_nbF (fK1 e (List.mem_toFinset.mp he))
  have h3 := dedges_of_table ht h2
  rwa [h1] at h3

theorem factK2 : ∀ e ∈ K0, (e.2, e.1) ∈ K0 :=
  fun e he => List.mem_toFinset.mpr (fK2 e (List.mem_toFinset.mp he))

theorem factK3 : ∀ v ∈ verts C52, ∃ e ∈ K0, e.1 = v := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := mem_vtab_of_verts hv
  obtain ⟨e, he, h⟩ := fK3 t ht
  exact ⟨e, List.mem_toFinset.mpr he, h⟩

theorem factK4 : ∀ e ∈ K0, ∀ e' ∈ K0, e.1 = e'.1 → e = e' :=
  fun e he e' he' => fK4 e (List.mem_toFinset.mp he) e' (List.mem_toFinset.mp he')

theorem factK5 : ∀ c ∈ C52, ∀ e ∈ K0, e.1 ∈ corners c → e.2 ∈ corners c := by
  intro c hc e he h
  obtain ⟨i, hi, rfl⟩ := mem_C52 hc
  exact mem_corners.mpr
    (fK5 i (List.mem_range.mpr hi) e (List.mem_toFinset.mp he) (mem_corners.mp h))

theorem factP1 : ∀ i ∈ range 52, ∃ p ∈ partsL, i ∈ p :=
  fun i hi => fP1 i (List.mem_range.mpr (mem_range.mp hi))

/-! ## `C52` is a hexagonal system -/

theorem reach : ∀ i, i < 52 →
    Relation.ReflTransGen (fun x y => y ∈ C52 ∧ y - x ∈ cellDir) (cellAt 0) (cellAt i) ∧
    Relation.ReflTransGen (fun x y => y ∈ C52 ∧ y - x ∈ cellDir) (cellAt i) (cellAt 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · obtain ⟨hlt, h1, h2⟩ := factPar i (mem_range.mpr hi) h0
      have hp : parL.getD i 0 < 52 := lt_trans hlt hi
      obtain ⟨a, b⟩ := ih _ hlt hp
      exact ⟨a.tail ⟨cellAt_mem hi, h1⟩, Relation.ReflTransGen.head ⟨cellAt_mem hp, h2⟩ b⟩

theorem hex0 : IsHexagonalSystem C52 := by
  refine ⟨⟨cellAt 0, cellAt_mem (by omega)⟩, factCentre, ?_, factEuler⟩
  intro c hc d hd
  obtain ⟨i, hi, rfl⟩ := mem_C52 hc
  obtain ⟨j, hj, rfl⟩ := mem_C52 hd
  exact (reach i hi).2.trans (reach j hj).1

/-! ## Lower bounds -/

/-- The set of the indices `i < 52` such that the bit `i` of `m` is 1. -/
def maskSet (m : ℕ) : Finset ℕ := ((List.range 52).filter fun i => m.testBit i).toFinset

/-- The set of hexagons with the bit mask `m`. -/
def setOf (m : ℕ) : Finset (ℤ × ℤ) := (maskSet m).image cellAt

/-- Test: `m < 2 ^ 52`, the set with the bit mask `m` has `k` hexagons, and no two hexagons of the
set share an edge. -/
def goodB (k m : ℕ) : Bool :=
  decide (m < 2 ^ 52) && (((List.range 52).filter fun i => m.testBit i).length == k) &&
    ((List.range 52).filter fun i => m.testBit i).all fun i => (nbrL.getD i 0) &&& m == 0

theorem mem_maskSet {m i : ℕ} : i ∈ maskSet m ↔ i < 52 ∧ m.testBit i = true := by
  simp [maskSet]

theorem good_spec {k m : ℕ} (h : goodB k m = true) :
    m < 2 ^ 52 ∧ setOf m ⊆ C52 ∧
      (∀ c ∈ setOf m, ∀ d ∈ setOf m, c ≠ d → Disjoint (corners c) (corners d)) ∧
      (setOf m).card = k := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_filter, List.mem_range, and_imp] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact cellAt_mem (mem_maskSet.mp hi).1
  · intro c hc d hd hcd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    obtain ⟨hi1, hi2⟩ := mem_maskSet.mp hi
    obtain ⟨hj1, hj2⟩ := mem_maskSet.mp hj
    have hij : i ≠ j := fun h => hcd (h ▸ rfl)
    refine (factD i (mem_range.mpr hi1) j (mem_range.mpr hj1) hij).mpr ?_
    have h4 := congrArg (fun x => x.testBit j) (h3 i hi1 hi2)
    simp only [Nat.testBit_and, hj2, Bool.and_true, Nat.zero_testBit] at h4
    exact h4
  · rw [setOf, card_image_of_injOn, maskSet,
      List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), h2]
    intro i hi j hj hij
    exact cellAt_inj i (mem_range.mpr (mem_maskSet.mp hi).1) j
      (mem_range.mpr (mem_maskSet.mp hj).1) hij

theorem setOf_inj {m m' : ℕ} (hm : m < 2 ^ 52) (hm' : m' < 2 ^ 52) (h : setOf m = setOf m') :
    m = m' := by
  have key : ∀ a b : ℕ, setOf a = setOf b → ∀ i, i < 52 → a.testBit i = true →
      b.testBit i = true := by
    intro a b hab i hi ha
    have h1 : cellAt i ∈ setOf b := hab ▸ mem_image_of_mem _ (mem_maskSet.mpr ⟨hi, ha⟩)
    obtain ⟨j, hj, hji⟩ := mem_image.mp h1
    obtain ⟨hj1, hj2⟩ := mem_maskSet.mp hj
    have := cellAt_inj j (mem_range.mpr hj1) i (mem_range.mpr hi) hji
    exact this ▸ hj2
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 52
  · have h1 := key m m' h i hi
    have h2 := key m' m h.symm i hi
    cases hm1 : m.testBit i <;> cases hm2 : m'.testBit i <;> simp_all
  · have hp : 2 ^ 52 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm' hp)]

/-- A strictly increasing list of good bit masks gives a lower bound for `clarCount C52 k`. -/
theorem lower_bound (k : ℕ) (L : List ℕ) (hs : L.Pairwise (· < ·))
    (hg : ∀ m ∈ L, goodB k m = true) : L.length ≤ clarCount C52 k := by
  refine length_le_clarCount C52 k K0 factK1 factK2 factK3 factK4 factK5 setOf L
    (hs.imp fun h => ne_of_lt h) ?_ ?_
  · intro a ha b hb hab
    exact setOf_inj (good_spec (hg a ha)).1 (good_spec (hg b hb)).1 hab
  · intro a ha
    exact (good_spec (hg a ha)).2

/-- Test for a list of bit masks: the list is strictly increasing, each bit mask `m` satisfies
`lo ≤ m < hi`, and each bit mask is good. -/
def chunkB (k lo hi : ℕ) (l : List ℕ) : Bool :=
  decide (lo ≤ hi) && incB l && l.all fun m => decide (lo ≤ m) && decide (m < hi) && goodB k m

/-- The property that `chunkB` tests. -/
def GoodList (k lo hi : ℕ) (l : List ℕ) : Prop :=
  lo ≤ hi ∧ l.Pairwise (· < ·) ∧ ∀ m ∈ l, lo ≤ m ∧ m < hi ∧ goodB k m = true

theorem chunk_spec {k lo hi : ℕ} {l : List ℕ} (h : chunkB k lo hi l = true) :
    GoodList k lo hi l := by
  simp only [chunkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, incB_nodup l h.1.2,
    fun m hm => ⟨(h.2 m hm).1.1, (h.2 m hm).1.2, (h.2 m hm).2⟩⟩

theorem good_append {k a b c : ℕ} {l1 l2 : List ℕ} (h1 : GoodList k a b l1)
    (h2 : GoodList k b c l2) : GoodList k a c (l1 ++ l2) := by
  refine ⟨h1.1.trans h2.1, List.pairwise_append.mpr ⟨h1.2.1, h2.2.1, fun x hx y hy =>
    lt_of_lt_of_le (h1.2.2 x hx).2.1 (h2.2.2 y hy).1⟩, ?_⟩
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact ⟨(h1.2.2 m h).1, lt_of_lt_of_le (h1.2.2 m h).2.1 h2.1, (h1.2.2 m h).2.2⟩
  · exact ⟨h1.1.trans (h2.2.2 m h).1, (h2.2.2 m h).2.1, (h2.2.2 m h).2.2⟩

/-! ## Upper bounds -/

/-- The vertices that are not a corner of a hexagon with an index in `l`. -/
def restL (l : List ℕ) : List (ℤ × ℤ) :=
  (vtab.filter fun t => t.2.1.all fun i => !l.contains i).map fun t => t.1

theorem restL_toFinset (l : List ℕ) (hl : ∀ i ∈ l, i < 52) :
    (restL l).toFinset = verts C52 \ verts (l.toFinset.image cellAt) := by
  ext v
  simp only [restL, List.mem_toFinset, List.mem_map, List.mem_filter, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, mem_sdiff, factV1,
    mem_verts, mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨t, ⟨ht, hall⟩, rfl⟩
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rintro ⟨i, hi, hc⟩
    exact hall i ((factV2 t ht i (mem_range.mpr (hl i hi))).mp hc) hi
  · rintro ⟨⟨t, ht, rfl⟩, hno⟩
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    intro i hi hil
    exact hno ⟨i, hil, (factV2 t ht i (mem_range.mpr (hl i hil))).mpr hi⟩

/-- An upper bound for `clarCount C52 k`. The enumeration gives each set of `k` pairwise disjoint
hexagons. The function `pmCount` gives a bound for the number of perfect matchings of the other
vertices. -/
theorem upper_bound (k skip : ℕ) (hk : 27 ≤ k + skip) :
    clarCount C52 k ≤
      (((enumParts adjB partsL skip []).filter fun l => decide (l.toFinset.card = k)).map
        fun l => pmCount nbF 210 (restL l)).sum := by
  have hsub : {p : Finset (ℤ × ℤ) × Finset ((ℤ × ℤ) × (ℤ × ℤ)) |
      IsClarCover C52 p.1 p.2 ∧ p.1.card = k} ⊆
      {p | ∃ l ∈ (enumParts adjB partsL skip []).filter fun l => decide (l.toFinset.card = k),
        p ∈ (fun M : Finset ((ℤ × ℤ) × (ℤ × ℤ)) => (l.toFinset.image cellAt, M)) ''
          matchings nbF (restL l).toFinset} := by
    rintro ⟨S, M⟩ ⟨⟨hS, hd, hsubE, hsym, hnot, huniq⟩, hcard⟩
    have hSI : ((range 52).filter fun i => cellAt i ∈ S).image cellAt = S := by
      ext c
      simp only [mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨_, hi⟩, rfl⟩
        exact hi
      · intro hc
        obtain ⟨i, hi, rfl⟩ := mem_C52 (hS hc)
        exact ⟨i, ⟨hi, hc⟩, rfl⟩
    have hI52 : ∀ i ∈ (range 52).filter fun i => cellAt i ∈ S, i ∈ range 52 :=
      fun i hi => (mem_filter.mp hi).1
    have hIcard : ((range 52).filter fun i => cellAt i ∈ S).card = k := by
      rw [← hcard, ← card_image_of_injOn (f := cellAt), hSI]
      intro i hi j hj hij
      exact cellAt_inj i (hI52 i hi) j (hI52 j hj) hij
    have hind : ∀ x ∈ (range 52).filter fun i => cellAt i ∈ S,
        ∀ y ∈ (range 52).filter fun i => cellAt i ∈ S, x ≠ y → adjB x y = false := by
      intro x hx y hy hxy
      refine (factD x (hI52 x hx) y (hI52 y hy) hxy).mp ?_
      exact hd _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
        fun h => hxy (cellAt_inj x (hI52 x hx) y (hI52 y hy) h)
    obtain ⟨l, hl, hlI⟩ := enumParts_complete adjB partsL skip []
      ((range 52).filter fun i => cellAt i ∈ S)
      (fun x hx => factP1 x (hI52 x hx))
      (fun p hp x hx y hy hxI hyI => by
        by_contra hne
        have h1 := factP2 p hp x hx y hy hne
        have h2 := hind x hxI y hyI hne
        rw [h1] at h2
        exact Bool.noConfusion h2)
      hind (by simp) (by rw [factP3, hIcard]; exact hk)
    simp only [List.toFinset_nil, union_empty] at hlI
    have hl52 : ∀ i ∈ l, i < 52 := fun i hi =>
      mem_range.mp (hI52 i (hlI ▸ List.mem_toFinset.mpr hi))
    refine ⟨l, List.mem_filter.mpr ⟨hl, by simp [hlI, hIcard]⟩, M, ?_, by rw [hlI, hSI]⟩
    refine ⟨hsym, fun e he => ⟨?_, factV3 e (hsubE he)⟩, fun v hv => ?_⟩
    · rw [restL_toFinset l hl52, hlI, hSI]
      exact mem_sdiff.mpr ⟨dedges_fst_mem (hsubE he), hnot e he⟩
    · rw [restL_toFinset l hl52, hlI, hSI] at hv
      exact huniq v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
  have henc := (Set.encard_le_encard hsub).trans
    (encard_exists_mem_le _ _ (fun l => pmCount nbF 210 (restL l)) (fun l _ =>
      (Set.encard_image_le _ _).trans (pmCount_sound nbF nbF_irrefl 210 (restL l) (by
        refine (List.toFinset_card_le _).trans ?_
        rw [restL, List.length_map, ← factV5]
        exact List.length_filter_le _ _))))
  have hfin := clarSet_finite C52 k
  rw [← hfin.cast_ncard_eq] at henc
  rw [clarCount]
  exact_mod_cast henc

end ClarCovering

end
