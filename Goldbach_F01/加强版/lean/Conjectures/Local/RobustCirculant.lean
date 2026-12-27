import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- A two-error rank lower bound for regular incidence matrices.
   Inspired by the cut-rank theorem in OpenAI, Arithmetic tensor geometry,
   section "A rank bound with two errors" (December 2026). We use a finite
   induced matching, then lift a minor equal to the identity modulo 2.
   The Frobenius cost below is measured AFTER clearing 2^b. -/
namespace GoldbachMatrix
open Finset
variable {α : Type} [DecidableEq α]
abbrev Edge (α : Type) := α × α

def fiber (M : Finset (Edge α)) (f : Edge α → α) (i : α) :=
  M.filter fun e => f e = i

def slice (M : Finset (Edge α)) (f : Edge α → α) (S : Finset α) :=
  M.filter fun e => f e ∈ S

lemma slice_card (M : Finset (Edge α)) (f : Edge α → α) (S : Finset α) :
    (slice M f S).card = ∑ i ∈ S, (fiber M f i).card :=
  (sum_card_fiberwise_eq_card_filter M S f).symm

lemma slice_le {M : Finset (Edge α)} {f : Edge α → α} {k : ℕ}
    (S : Finset α) (h : ∀ i, (fiber M f i).card ≤ k) :
    (slice M f S).card ≤ S.card * k := by
  rw [slice_card]
  exact (sum_le_sum (g := fun _ => k) (fun i _ => h i)).trans_eq (by simp)

section
variable [Fintype α]

def heavy (D : Finset (Edge α)) (f : Edge α → α) (k : ℕ) :=
  univ.filter fun i => k < (fiber D f i).card

lemma price_heavy {M : Finset (Edge α)} {f : Edge α → α} {k : ℕ}
    (D : Finset (Edge α)) (h : ∀ i, (fiber M f i).card ≤ k) :
    (slice M f (heavy D f k)).card ≤ D.card := by
  refine le_trans ?_ (card_le_card (filter_subset (fun e => f e ∈ heavy D f k) D))
  change _ ≤ (slice D f (heavy D f k)).card
  rw [slice_card, slice_card]
  refine sum_le_sum fun i hi => (h i).trans ?_
  exact (mem_filter.mp hi).2.le

lemma light_line {M D : Finset (Edge α)} {f : Edge α → α} {k : ℕ} {i : α}
    (hm : (fiber M f i).card ≤ k) (hi : i ∉ heavy D f k) :
    (fiber (M ∪ D) f i).card ≤ 2*k := by
  have hd : (fiber D f i).card ≤ k :=
    not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  have he : fiber (M ∪ D) f i = fiber M f i ∪ fiber D f i := by
    ext; simp [fiber]; tauto
  rw [he, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add hm hd)

end

def touch (M U : Finset (Edge α)) (x : Edge α) : Finset (Edge α) :=
  M.filter fun y => (x.1,y.2) ∈ U ∨ (y.1,x.2) ∈ U

lemma touch_le {M U : Finset (Edge α)} {k : ℕ} (x : Edge α)
    (hr : ∀ i, (fiber M Prod.fst i).card ≤ k)
    (hc : ∀ j, (fiber M Prod.snd j).card ≤ k)
    (hx : (fiber U Prod.fst x.1).card ≤ 2*k)
    (hy : (fiber U Prod.snd x.2).card ≤ 2*k) :
    (touch M U x).card ≤ 4*k^2 := by
  let R := (fiber U Prod.fst x.1).image Prod.snd
  let C := (fiber U Prod.snd x.2).image Prod.fst
  have hsub : touch M U x ⊆ slice M Prod.snd R ∪ slice M Prod.fst C := by
    intro y h
    obtain ⟨hm,h1|h2⟩ := mem_filter.mp h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,mem_image.mpr
        ⟨(x.1,y.2),mem_filter.mpr ⟨h1,rfl⟩,rfl⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,mem_image.mpr
        ⟨(y.1,x.2),mem_filter.mpr ⟨h2,rfl⟩,rfl⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (slice_le R hc) (slice_le C hr)).trans ?_
  have hR : R.card ≤ 2*k := card_image_le.trans hx
  have hC : C.card ≤ 2*k := card_image_le.trans hy
  calc
    _ ≤ 2*k*k + 2*k*k := Nat.add_le_add (Nat.mul_le_mul_right k hR) (Nat.mul_le_mul_right k hC)
    _ = _ := by ring

def isolated (I U : Finset (Edge α)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (x.1,y.2) ∉ U

lemma greedy {M U : Finset (Edge α)} {c : ℕ} (hMU : M ⊆ U)
    (S : Finset (Edge α)) (hs : S ⊆ M) (hsmall : ∀ x ∈ S, (touch M U x).card ≤ c) :
    ∃ I : Finset (Edge α), I ⊆ S ∧ isolated I U ∧ S.card ≤ I.card*c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx⟩ := hn
      have hxx : x ∈ touch M U x := mem_filter.mpr ⟨hs hx, Or.inl (hMU (hs hx))⟩
      let R := S \ touch M U x
      have hR : R ⊂ S := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hxx⟩
      obtain ⟨I,hi,hiso,hcard⟩ := ih R hR (hR.1.trans hs) (fun y hy => hsmall y (hR.1 hy))
      have hxi : x ∉ I := fun h => (mem_sdiff.mp (hi h)).2 hxx
      have sep (y) (hy : y ∈ I) : (x.1,y.2) ∉ U ∧ (y.1,x.2) ∉ U := by
        have h1 := (mem_sdiff.mp (hi hy)).2
        have h2 := hs (hR.1 (hi hy))
        exact not_or.mp (fun e => h1 (mem_filter.mpr ⟨h2,e⟩))
      refine ⟨insert x I, insert_subset hx (hi.trans hR.1), ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|hAI
        · rcases mem_insert.mp hb with rfl|hBI
          · exact (hab rfl).elim
          · exact (sep _ hBI).1
        · rcases mem_insert.mp hb with rfl|hBI
          · exact (sep _ hAI).2
          · exact hiso _ hAI _ hBI hab
      · have hcover : S ⊆ R ∪ touch M U x := by
          intro y hy
          by_cases h : y ∈ touch M U x
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
        rw [card_insert_of_notMem hxi, Nat.succ_mul]
        exact (card_le_card hcover).trans
          ((card_union_le _ _).trans (Nat.add_le_add hcard (hsmall x hx)))
    · exact ⟨∅,empty_subset _,by simp [isolated],by simp [not_nonempty_iff_eq_empty.mp hn]⟩

variable [Fintype α]

/-- At most three copies of the number of erroneous entries are discarded.
    The remaining selected entries form an identity minor in the mask. -/
lemma matching (M D : Finset (Edge α)) (k : ℕ)
    (hr : ∀ i, (fiber M Prod.fst i).card ≤ k)
    (hc : ∀ j, (fiber M Prod.snd j).card ≤ k) :
    ∃ I : Finset (Edge α), I ⊆ M \ D ∧ isolated I (M ∪ D) ∧
      M.card ≤ I.card * (4*k^2) + 3*D.card := by
  let R := slice M Prod.fst (heavy D Prod.fst k)
  let C := slice M Prod.snd (heavy D Prod.snd k)
  let L := D ∪ (R ∪ C)
  let S := M \ L
  have hr' : R.card ≤ D.card := price_heavy D hr
  have hc' : C.card ≤ D.card := price_heavy D hc
  have hl : L.card ≤ 3*D.card := by
    have := card_union_le D (R ∪ C)
    have := this.trans (Nat.add_le_add_left (card_union_le R C) D.card)
    unfold L
    omega
  have hs : S ⊆ M := sdiff_subset
  have hs' : S ⊆ M \ D := by
    intro x hx
    exact mem_sdiff.mpr ⟨hs hx,fun hd => (mem_sdiff.mp hx).2 (mem_union_left _ hd)⟩
  have hsmall (x) (hx : x ∈ S) : (touch M (M ∪ D) x).card ≤ 4*k^2 := by
    have hbad := (mem_sdiff.mp hx).2
    have hu : x.1 ∉ heavy D Prod.fst k := by
      intro h
      exact hbad (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs hx,h⟩)))
    have hv : x.2 ∉ heavy D Prod.snd k := by
      intro h
      exact hbad (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hs hx,h⟩)))
    exact touch_le x hr hc (light_line (hr _) hu) (light_line (hc _) hv)
  obtain ⟨I,hi,hiso,hcI⟩ := greedy (subset_union_left (s₂:=D)) S hs hsmall
  have hcover : M ⊆ S ∪ L := by
    intro x hx
    by_cases h : x ∈ L
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact ⟨I,hi.trans hs',hiso,(card_le_card hcover).trans
    ((card_union_le _ _).trans (Nat.add_le_add hcI hl))⟩

def diff (M : Finset (Edge α)) (b q : ℕ) (Z G : Matrix α α ℤ) (e : Edge α) :=
  (if e ∈ M then (2:ℤ)^b else 0) - Z e.1 e.2 - 2^(b+q+1)*G e.1 e.2

def squareCost (M : Finset (Edge α)) (b q : ℕ) (Z G : Matrix α α ℤ) : ℕ :=
  ∑ e : α × α, (diff M b q Z G e).natAbs^2

def errors (M : Finset (Edge α)) (b q : ℕ) (Z G : Matrix α α ℤ) :=
  univ.filter fun e => diff M b q Z G e ≠ 0

lemma errors_le (M : Finset (Edge α)) (b q : ℕ) (Z G : Matrix α α ℤ) :
    (errors M b q Z G).card ≤ squareCost M b q Z G := by
  let D := errors M b q Z G
  calc
    _ = ∑ _e ∈ D, (1:ℕ) := by simp [D]
    _ ≤ ∑ e ∈ D, (diff M b q Z G e).natAbs^2 := by
      refine sum_le_sum fun e he => Nat.one_le_pow 2 _ ?_
      exact Int.natAbs_pos.mpr (mem_filter.mp he).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

def rational (Z : Matrix α α ℤ) := Z.map (fun a => (a:ℚ))

/-- Select a kernel-certifiable minor by simultaneous archimedean and
    2-adic control. There is no bound on the size of G. -/
lemma rank_from_isolated {M I : Finset (Edge α)} {b q : ℕ} {Z G : Matrix α α ℤ}
    (hi : I ⊆ M \ errors M b q Z G)
    (ho : isolated I (M ∪ errors M b q Z G)) :
    I.card ≤ (rational Z).rank := by
  let f : ↥I → α := fun i => i.val.1
  let g : ↥I → α := fun i => i.val.2
  let T : Matrix (↥I) (↥I) ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - (2:ℤ)^(q+1)*G (f i) (g j)
  have hclean (i j : ↥I) :
      (f i,g j) ∉ errors M b q Z G ∧ ((f i,g j) ∈ M ↔ i = j) := by
    by_cases h : i = j
    · subst j
      obtain ⟨hm,hd⟩ := mem_sdiff.mp (hi i.property)
      exact ⟨hd,iff_of_true hm rfl⟩
    · have hn := ho _ i.property _ j.property (fun he => h (Subtype.ext he))
      exact ⟨fun e => hn (mem_union_right _ e),
        iff_of_false (fun e => hn (mem_union_left _ e)) h⟩
  have hblock : (rational Z).submatrix f g = (2:ℚ)^b • (T.map fun z => (z:ℚ)) := by
    ext i j
    obtain ⟨hd,hm⟩ := hclean i j
    have he : diff M b q Z G (f i,g j) = 0 :=
      Classical.byContradiction fun h => hd (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold diff at he
    simp only [hm] at he
    have hz : Z (f i) (g j) = (2:ℤ)^b * T i j := by
      unfold T
      simp only [Matrix.of_apply]
      rw [Nat.add_assoc, pow_add] at he
      split <;> rename_i h
      · rw [ite_eq_left h] at he
        linarith only [he]
      · rw [ite_eq_right h] at he
        linarith only [he]
    change (Z (f i) (g j) : ℚ) = (2:ℚ)^b * (T i j:ℚ)
    exact_mod_cast hz
  have hmod : T.map (fun z => (z : ZMod 2)) = 1 := by
    ext i j
    have hz : (2:ZMod 2) = 0 := by decide
    by_cases hij : i = j <;>
      simp [T, Matrix.one_apply, hij, hz, pow_succ]
  have hdet : T.det ≠ 0 := by
    intro h
    have ha : (T.det : ZMod 2) = 1 := by rw [Int.cast_det, hmod, Matrix.det_one]
    rw [h, Int.cast_zero] at ha
    exact zero_ne_one ha
  have ht : ((rational Z).submatrix f g).det ≠ 0 := by
    rw [hblock, Matrix.det_smul, ← Int.cast_det]
    exact mul_ne_zero (by positivity) (by exact_mod_cast hdet)
  have hr := Matrix.rank_submatrix_le (rational Z) f g
  rw [Matrix.rank_of_det_ne_zero ht, Fintype.card_coe] at hr
  exact hr

theorem two_error_bound (M : Finset (Edge α)) (k b q : ℕ) (Z G : Matrix α α ℤ)
    (hr : ∀ i, (fiber M Prod.fst i).card ≤ k)
    (hc : ∀ j, (fiber M Prod.snd j).card ≤ k) :
    M.card ≤ (rational Z).rank * (4*k^2) + 3*squareCost M b q Z G := by
  obtain ⟨I,hi,ho,hI⟩ := matching M (errors M b q Z G) k hr hc
  exact hI.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (rank_from_isolated hi ho))
    (Nat.mul_le_mul_left 3 (errors_le M b q Z G)))

variable [AddCommGroup α]

def circulant (A : Finset α) : Finset (Edge α) :=
  univ.filter fun x => x.2 - x.1 ∈ A

lemma row_size (A : Finset α) (i : α) :
    (fiber (circulant A) Prod.fst i).card = A.card := by
  symm
  refine card_bij (fun a _ => (i,a+i)) ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using ha⟩,rfl⟩
  · intro a _ b _ h
    exact add_right_cancel (congrArg Prod.snd h)
  · rintro ⟨x,y⟩ h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    change x = i at h2
    subst x
    exact ⟨y-i,(mem_filter.mp h1).2,by simp⟩

lemma col_size (A : Finset α) (j : α) :
    (fiber (circulant A) Prod.snd j).card = A.card := by
  symm
  refine card_bij (fun a _ => (j-a,j)) ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using ha⟩,rfl⟩
  · intro a _ b _ h
    have h' : j-a = j-b := congrArg Prod.fst h
    simpa only [sub_sub_cancel] using congrArg (fun x => j-x) h'
  · rintro ⟨x,y⟩ h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    change y = j at h2
    subst y
    exact ⟨j-x,(mem_filter.mp h1).2,by simp⟩

theorem circulant_bound (A : Finset α) (b q : ℕ) (Z G : Matrix α α ℤ) :
    Fintype.card α * A.card ≤ (rational Z).rank * (4*A.card^2) +
      3*squareCost (circulant A) b q Z G := by
  have h := two_error_bound (circulant A) A.card b q Z G
    (fun i => (row_size A i).le) (fun j => (col_size A j).le)
  have hc := slice_card (circulant A) Prod.fst univ
  simp_rw [row_size] at hc
  simp [slice] at hc
  rwa [hc] at h

theorem robust_rank (A : Finset α) (b q : ℕ) (Z G : Matrix α α ℤ)
    (ha : 0 < A.card)
    (he : 6 * squareCost (circulant A) b q Z G ≤ Fintype.card α * A.card) :
    Fintype.card α ≤ 8 * (rational Z).rank * A.card := by
  have h := circulant_bound A b q Z G
  apply Nat.le_of_mul_le_mul_right _ ha
  linarith only [h, he]

end GoldbachMatrix

open GoldbachMatrix in
theorem Conjectures.Local.RobustCirculant : (by
  classical
  exact ∀ (H : ℕ) [NeZero H] (A : Finset (ZMod H)) (b q : ℕ)
      (Z G : Matrix (ZMod H) (ZMod H) ℤ),
    let E := ∑ e : ZMod H × ZMod H,
      ((if e.2 - e.1 ∈ A then (2:ℤ)^b else 0) - Z e.1 e.2 -
        2^(b+q+1)*G e.1 e.2).natAbs^2
    let R := (Z.map (fun z => (z:ℚ))).rank
    H*A.card ≤ R*(4*A.card^2) + 3*E ∧ (0 < A.card → 6*E ≤ H*A.card → H ≤ 8*R*A.card)) := by
  classical
  intro H hH A b q Z G E R
  have hE : E = squareCost (circulant A) b q Z G := by
    unfold E squareCost diff circulant
    simp
  rw [hE]
  have h₁ := circulant_bound A b q Z G
  have h₂ := robust_rank A b q Z G
  rw [ZMod.card] at h₁ h₂
  exact ⟨h₁,h₂⟩
