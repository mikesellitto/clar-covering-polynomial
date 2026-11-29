module

public import ClarCovering.Defs

/-!
# General lemmas

This file does not depend on the counterexample.

Credit and licence. A part of this file is adapted from the file `proofs/arxiv-1912.03680.lean`
of pull request 81549 of lefttosolve2/open-math-agents (author: GitHub user xor2k, licence
Apache-2.0, https://github.com/lefttosolve2/open-math-agents/pull/81549). That file disproves
Conjecture 4.1 of the same paper. The first 220 lines of that file and the list of its
declarations were read before this file was written. These declarations are adapted from it,
with these counterparts:

* `cover_of_kekule` from `resonant_of_matching`,
* `incB` and `incB_nodup` from `sortedB` and `sortedB_pairwise` (almost without change),
* `enumParts` from `enum`,
* `card_le_length_parts` from `card_le_parts`,
* `enumParts_complete` from `enum_complete`,
* `clarSet_finite` from `finiteA`,
* `length_le_clarCount` from `lower`.

A comparison of commit 4344213 (before this note was added) gave this result: of the 281 lines
of this file with more than 12 characters, 45 lines are identical to lines of that file. These declarations are new: `mem_verts`, `dedges_fst_mem`, `restrictK`, `matchings`,
`pmCount`, `encard_exists_mem_le`, `matchings_empty`, `pmCount_sound`.

Licence of this file: MIT, with Apache-2.0 for the adapted parts.
-/

@[expose] public section

namespace ClarCovering

open Finset

theorem mem_verts {H : Finset (ℤ × ℤ)} {v : ℤ × ℤ} : v ∈ verts H ↔ ∃ c ∈ H, v ∈ corners c := by
  simp [verts]

theorem dedges_fst_mem {H : Finset (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)} (h : e ∈ dedges H) :
    e.1 ∈ verts H := by
  simp only [dedges, mem_biUnion, mem_filter, mem_product] at h
  obtain ⟨c, hc, ⟨h1, _⟩, _⟩ := h
  exact mem_verts.mpr ⟨c, hc, h1⟩

/-- The set of the Clar covers with `k` hexagons is finite. -/
theorem clarSet_finite (H : Finset (ℤ × ℤ)) (k : ℕ) :
    {p : Finset (ℤ × ℤ) × Finset ((ℤ × ℤ) × (ℤ × ℤ)) |
      IsClarCover H p.1 p.2 ∧ p.1.card = k}.Finite := by
  apply Set.Finite.subset (H.powerset ×ˢ (dedges H).powerset).finite_toSet
  rintro ⟨S, M⟩ ⟨h, _⟩
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset]
  exact ⟨h.1, h.2.2.1⟩

/-! ## Lower bounds -/

/-- The edges of `K` that do not meet a hexagon of `S`. -/
def restrictK (K : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (S : Finset (ℤ × ℤ)) :
    Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  K.filter fun e => e.1 ∉ verts S

/-- Let `K` be a Kekulé structure of `H` such that each hexagon of `H` is alternating. Then each
set `S` of pairwise disjoint hexagons gives a Clar cover. -/
theorem cover_of_kekule (H S : Finset (ℤ × ℤ)) (K : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hK1 : K ⊆ dedges H) (hK2 : ∀ e ∈ K, (e.2, e.1) ∈ K)
    (hK3 : ∀ v ∈ verts H, ∃ e ∈ K, e.1 = v)
    (hK4 : ∀ e ∈ K, ∀ e' ∈ K, e.1 = e'.1 → e = e')
    (hK5 : ∀ c ∈ H, ∀ e ∈ K, e.1 ∈ corners c → e.2 ∈ corners c)
    (hS : S ⊆ H) (hd : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint (corners c) (corners d)) :
    IsClarCover H S (restrictK K S) := by
  refine ⟨hS, hd, (filter_subset _ _).trans hK1, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨heK, hne⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨hK2 e heK, ?_⟩
    intro h
    obtain ⟨c, hc, hcc⟩ := mem_verts.mp h
    exact hne (mem_verts.mpr ⟨c, hc, hK5 c (hS hc) (e.2, e.1) (hK2 e heK) hcc⟩)
  · intro e he
    exact (mem_filter.mp he).2
  · intro v hv hvS
    obtain ⟨e, he, hev⟩ := hK3 v hv
    refine ⟨e, ⟨mem_filter.mpr ⟨he, hev ▸ hvS⟩, hev⟩, ?_⟩
    rintro e' ⟨he', hev'⟩
    exact hK4 e' (mem_filter.mp he').1 e he (hev'.trans hev.symm)

/-- A list of `n` different sets of `k` pairwise disjoint hexagons gives `n ≤ clarCount H k`. -/
theorem length_le_clarCount (H : Finset (ℤ × ℤ)) (k : ℕ) (K : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hK1 : K ⊆ dedges H) (hK2 : ∀ e ∈ K, (e.2, e.1) ∈ K)
    (hK3 : ∀ v ∈ verts H, ∃ e ∈ K, e.1 = v)
    (hK4 : ∀ e ∈ K, ∀ e' ∈ K, e.1 = e'.1 → e = e')
    (hK5 : ∀ c ∈ H, ∀ e ∈ K, e.1 ∈ corners c → e.2 ∈ corners c)
    (f : ℕ → Finset (ℤ × ℤ)) (L : List ℕ) (hnd : L.Nodup)
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (hgood : ∀ a ∈ L, f a ⊆ H ∧
      (∀ c ∈ f a, ∀ d ∈ f a, c ≠ d → Disjoint (corners c) (corners d)) ∧ (f a).card = k) :
    L.length ≤ clarCount H k := by
  have hcard : (L.toFinset.image fun a => (f a, restrictK K (f a))).card = L.length := by
    rw [card_image_of_injOn, List.toFinset_card_of_nodup hnd]
    intro a ha b hb hab
    exact hinj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) (Prod.ext_iff.mp hab).1
  rw [← hcard, ← Set.ncard_coe_finset, clarCount]
  apply Set.ncard_le_ncard _ (clarSet_finite H k)
  intro p hp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hp)
  obtain ⟨h1, h2, h3⟩ := hgood a (List.mem_toFinset.mp ha)
  exact ⟨cover_of_kekule H (f a) K hK1 hK2 hK3 hK4 hK5 h1 h2, h3⟩

/-- Linear test that a list of numbers is strictly increasing. -/
def incB : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && incB (b :: l)
  | _ => true

theorem incB_nodup : ∀ l : List ℕ, incB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [incB, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := incB_nodup (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-! ## Upper bounds: sets of pairwise disjoint hexagons -/

/-- Enumeration of lists of numbers. Each list takes at most one number from each part of `ps`.
No two numbers of a list are adjacent. Each list misses at most `k` parts. The list `ch` holds the
numbers chosen up to now. -/
def enumParts (adj : ℕ → ℕ → Bool) : List (List ℕ) → ℕ → List ℕ → List (List ℕ)
  | [], _, ch => [ch]
  | p :: ps, k, ch =>
    (if k = 0 then [] else enumParts adj ps (k - 1) ch) ++
      (p.filter fun c => ch.all fun y => !adj c y).flatMap fun c => enumParts adj ps k (c :: ch)

/-- A set that has at most one element in each part has at most as many elements as parts. -/
theorem card_le_length_parts (ps : List (List ℕ)) :
    ∀ I : Finset ℕ, (∀ x ∈ I, ∃ p ∈ ps, x ∈ p) →
      (∀ p ∈ ps, ∀ x ∈ p, ∀ y ∈ p, x ∈ I → y ∈ I → x = y) → I.card ≤ ps.length := by
  induction ps with
  | nil =>
    intro I h _
    have hI : I = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨p, hp, _⟩ := h x hx
      simp at hp
    simp [hI]
  | cons p ps ih =>
    intro I h1 h2
    have h3 : (I.filter fun x => x ∈ p).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      rw [mem_filter] at hx hy
      exact h2 p List.mem_cons_self x hx.2 y hy.2 hx.1 hy.1
    have h4 : (I.filter fun x => ¬ x ∈ p).card ≤ ps.length := by
      apply ih
      · intro x hx
        rw [mem_filter] at hx
        obtain ⟨q, hq, hxq⟩ := h1 x hx.1
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd hxq hx.2
        · exact ⟨q, hq, hxq⟩
      · intro q hq x hx y hy hxI hyI
        exact h2 q (List.mem_cons_of_mem _ hq) x hx y hy (mem_filter.mp hxI).1 (mem_filter.mp hyI).1
    have h5 := card_filter_add_card_filter_not (s := I) (fun x => x ∈ p)
    simp only [List.length_cons]
    omega

/-- The enumeration `enumParts` is complete. -/
theorem enumParts_complete (adj : ℕ → ℕ → Bool) (ps : List (List ℕ)) :
    ∀ (k : ℕ) (ch : List ℕ) (I : Finset ℕ),
      (∀ x ∈ I, ∃ p ∈ ps, x ∈ p) →
      (∀ p ∈ ps, ∀ x ∈ p, ∀ y ∈ p, x ∈ I → y ∈ I → x = y) →
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → adj x y = false) →
      (∀ x ∈ I, ∀ y ∈ ch, adj x y = false) →
      ps.length ≤ I.card + k →
      ∃ l ∈ enumParts adj ps k ch, l.toFinset = I ∪ ch.toFinset := by
  induction ps with
  | nil =>
    intro k ch I h1 _ _ _ _
    have hI : I = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨p, hp, _⟩ := h1 x hx
      simp at hp
    exact ⟨ch, by simp [enumParts], by simp [hI]⟩
  | cons p ps ih =>
    intro k ch I h1 h2 h3 h4 h5
    have h2' : ∀ q ∈ ps, ∀ x ∈ q, ∀ y ∈ q, x ∈ I → y ∈ I → x = y :=
      fun q hq => h2 q (List.mem_cons_of_mem _ hq)
    simp only [List.length_cons] at h5
    by_cases hex : ∃ c ∈ I, c ∈ p
    · obtain ⟨c, hcI, hcp⟩ := hex
      have hrest : ∀ x ∈ I.erase c, ∃ q ∈ ps, x ∈ q := by
        intro x hx
        obtain ⟨hxc, hxI⟩ := mem_erase.mp hx
        obtain ⟨q, hq, hxq⟩ := h1 x hxI
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd (h2 q List.mem_cons_self x hxq c hcp hxI hcI) hxc
        · exact ⟨q, hq, hxq⟩
      obtain ⟨l, hl, hlI⟩ := ih k (c :: ch) (I.erase c) hrest
        (fun q hq x hx y hy hxI hyI =>
          h2' q hq x hx y hy (mem_of_mem_erase hxI) (mem_of_mem_erase hyI))
        (fun x hx y hy hxy => h3 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)
        (by
          intro x hx y hy
          obtain ⟨hxc, hxI⟩ := mem_erase.mp hx
          rcases List.mem_cons.mp hy with rfl | hy
          · exact h3 x hxI y hcI hxc
          · exact h4 x hxI y hy)
        (by
          have := card_erase_add_one hcI
          omega)
      refine ⟨l, ?_, ?_⟩
      · simp only [enumParts, List.mem_append, List.mem_flatMap, List.mem_filter]
        right
        refine ⟨c, ⟨hcp, ?_⟩, hl⟩
        simp only [List.all_eq_true, Bool.not_eq_true']
        exact fun y hy => h4 c hcI y hy
      · rw [hlI]
        ext x
        simp only [mem_union, mem_erase, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro (⟨_, hx⟩ | rfl | hx)
          · exact Or.inl hx
          · exact Or.inl hcI
          · exact Or.inr hx
        · rintro (hx | hx)
          · by_cases hxc : x = c
            · exact Or.inr (Or.inl hxc)
            · exact Or.inl ⟨hxc, hx⟩
          · exact Or.inr (Or.inr hx)
    · have hcov : ∀ x ∈ I, ∃ q ∈ ps, x ∈ q := by
        intro x hx
        obtain ⟨q, hq, hxq⟩ := h1 x hx
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd ⟨x, hx, hxq⟩ hex
        · exact ⟨q, hq, hxq⟩
      have hb := card_le_length_parts ps I hcov h2'
      have hk : k ≠ 0 := by omega
      obtain ⟨l, hl, hlI⟩ := ih (k - 1) ch I hcov h2' h3 h4 (by omega)
      refine ⟨l, ?_, hlI⟩
      simp only [enumParts, List.mem_append]
      left
      simp [hk, hl]

/-! ## Upper bounds: perfect matchings -/

section Matching

variable {α : Type} [DecidableEq α]

/-- The perfect matchings of the vertex set `R`. A matching holds each edge in the two directions.
The list `nb v` holds the possible partners of the vertex `v`. -/
def matchings (nb : α → List α) (R : Finset α) : Set (Finset (α × α)) :=
  {M | (∀ e ∈ M, (e.2, e.1) ∈ M) ∧ (∀ e ∈ M, e.1 ∈ R ∧ e.2 ∈ nb e.1) ∧
    ∀ v ∈ R, ∃! e, e ∈ M ∧ e.1 = v}

/-- An upper bound for the number of perfect matchings of the vertices in the list. The first
argument is a bound for the depth of the recursion. -/
def pmCount (nb : α → List α) : ℕ → List α → ℕ
  | _, [] => 1
  | 0, _ :: _ => 0
  | f + 1, v :: R =>
    ((nb v).map fun w =>
      if w ∈ R then pmCount nb f (R.filter fun x => decide (x ≠ v) && decide (x ≠ w)) else 0).sum

theorem encard_exists_mem_le {β γ : Type} (L : List β) (A : β → Set γ) (g : β → ℕ)
    (h : ∀ b ∈ L, (A b).encard ≤ g b) :
    {x | ∃ b ∈ L, x ∈ A b}.encard ≤ ((L.map g).sum : ℕ) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hs : {x | ∃ b' ∈ b :: L, x ∈ A b'} = A b ∪ {x | ∃ b' ∈ L, x ∈ A b'} := by
      ext x
      simp
    rw [hs]
    calc (A b ∪ {x | ∃ b' ∈ L, x ∈ A b'}).encard
        ≤ (A b).encard + {x | ∃ b' ∈ L, x ∈ A b'}.encard := Set.encard_union_le _ _
      _ ≤ (g b : ℕ∞) + ((L.map g).sum : ℕ) :=
        add_le_add (h b List.mem_cons_self) (ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
      _ = (((b :: L).map g).sum : ℕ) := by simp

omit [DecidableEq α] in
theorem matchings_empty (nb : α → List α) : (matchings nb ∅).encard ≤ 1 := by
  have : matchings nb ∅ ⊆ {∅} := by
    intro M hM
    rw [Set.mem_singleton_iff]
    exact eq_empty_of_forall_notMem fun e he => by simpa using (hM.2.1 e he).1
  exact (Set.encard_le_encard this).trans (by simp)

theorem pmCount_sound (nb : α → List α) (hnb : ∀ v, v ∉ nb v) :
    ∀ (f : ℕ) (l : List α), l.toFinset.card ≤ f →
      (matchings nb l.toFinset).encard ≤ (pmCount nb f l : ℕ) := by
  intro f
  induction f with
  | zero =>
    intro l hl
    cases l with
    | nil => simpa [pmCount] using matchings_empty nb
    | cons v R => simp at hl
  | succ f ih =>
    intro l hl
    cases l with
    | nil => simpa [pmCount] using matchings_empty nb
    | cons v R =>
      have hsub : matchings nb (v :: R).toFinset ⊆ {M | ∃ w ∈ nb v, M ∈
          (if w ∈ R then (fun M' : Finset (α × α) => M' ∪ {(v, w), (w, v)}) ''
            matchings nb (R.filter fun x => decide (x ≠ v) && decide (x ≠ w)).toFinset
          else (∅ : Set (Finset (α × α))))} := by
        rintro M ⟨hsym, hmem, huniq⟩
        have hv : v ∈ (v :: R).toFinset := by simp
        obtain ⟨e, ⟨heM, hev⟩, _⟩ := huniq v hv
        have hwnb : e.2 ∈ nb v := hev ▸ (hmem e heM).2
        have he : e = (v, e.2) := Prod.ext hev rfl
        have hvw : (v, e.2) ∈ M := he ▸ heM
        have hwv : (e.2, v) ∈ M := hsym _ hvw
        have hwl : e.2 ∈ (v :: R).toFinset := (hmem _ hwv).1
        have hne : e.2 ≠ v := fun h => hnb v (h ▸ hwnb)
        have hwR : e.2 ∈ R := by
          rcases List.mem_cons.mp (List.mem_toFinset.mp hwl) with h | h
          · exact absurd h hne
          · exact h
        have uv : ∀ e' ∈ M, e'.1 = v → e' = (v, e.2) := fun e' he' h =>
          (huniq v hv).unique ⟨he', h⟩ ⟨hvw, rfl⟩
        have uw : ∀ e' ∈ M, e'.1 = e.2 → e' = (e.2, v) := fun e' he' h =>
          (huniq e.2 hwl).unique ⟨he', h⟩ ⟨hwv, rfl⟩
        refine ⟨e.2, hwnb, ?_⟩
        simp only [hwR, ↓reduceIte]
        refine ⟨M.filter fun e' => e'.1 ≠ v ∧ e'.1 ≠ e.2, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro e' he'
          obtain ⟨h1, h2, h3⟩ := mem_filter.mp he'
          refine mem_filter.mpr ⟨hsym e' h1, ?_, ?_⟩
          · intro h
            have := uv _ (hsym e' h1) h
            exact h3 (Prod.ext_iff.mp this).2
          · intro h
            have := uw _ (hsym e' h1) h
            exact h2 (Prod.ext_iff.mp this).2
        · intro e' he'
          obtain ⟨h1, h2, h3⟩ := mem_filter.mp he'
          refine ⟨?_, (hmem e' h1).2⟩
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hmem e' h1).1) with h | h
          · exact absurd h h2
          · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h, by simp [h2, h3]⟩)
        · intro u hu
          obtain ⟨huR, hu2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2
          have hul : u ∈ (v :: R).toFinset := List.mem_toFinset.mpr (List.mem_cons_of_mem _ huR)
          obtain ⟨e', ⟨he'M, he'u⟩, hu'⟩ := huniq u hul
          refine ⟨e', ⟨mem_filter.mpr ⟨he'M, he'u ▸ hu2.1, he'u ▸ hu2.2⟩, he'u⟩, ?_⟩
          rintro e'' ⟨he'', h''⟩
          exact hu' e'' ⟨(mem_filter.mp he'').1, h''⟩
        · ext e'
          simp only [mem_union, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro (⟨h, _, _⟩ | rfl | rfl)
            · exact h
            · exact hvw
            · exact hwv
          · intro h
            by_cases h1 : e'.1 = v
            · exact Or.inr (Or.inl (uv e' h h1))
            · by_cases h2 : e'.1 = e.2
              · exact Or.inr (Or.inr (uw e' h h2))
              · exact Or.inl ⟨h, h1, h2⟩
      refine (Set.encard_le_encard hsub).trans ?_
      have key := encard_exists_mem_le (nb v)
        (fun w => if w ∈ R then (fun M' : Finset (α × α) => M' ∪ {(v, w), (w, v)}) ''
            matchings nb (R.filter fun x => decide (x ≠ v) && decide (x ≠ w)).toFinset
          else (∅ : Set (Finset (α × α))))
        (fun w => if w ∈ R then
            pmCount nb f (R.filter fun x => decide (x ≠ v) && decide (x ≠ w)) else 0)
        (by
          intro w _
          by_cases hw : w ∈ R
          · simp only [hw, ↓reduceIte]
            refine (Set.encard_image_le _ _).trans (ih _ ?_)
            have h1 : (R.filter fun x => decide (x ≠ v) && decide (x ≠ w)).toFinset ⊆
                (v :: R).toFinset.erase v := by
              intro x hx
              obtain ⟨hxR, hx2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hx2
              exact mem_erase.mpr ⟨hx2.1, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hxR)⟩
            have h2 := card_le_card h1
            have h3 := card_erase_add_one (s := (v :: R).toFinset) (a := v) (by simp)
            omega
          · simp [hw])
      exact key

end Matching

end ClarCovering

end
