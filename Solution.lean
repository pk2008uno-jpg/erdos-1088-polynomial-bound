module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial bound for distinct distances in high dimension

This file proves Rainbow1088.distinct_distances for every finite subset
of real coordinate space and every n ≥ 3. Squared distances are expanded
as sums of squares. A second statement removes all local definitions
from the conclusion.

Toolchain Lean 4.33.0, mathlib at db584cd6d46c92f209a44c0f1c829460d327499d.
AI-generated research draft for independent review.
-/

/-! The definitions shared by the moment argument and the counting step. -/
noncomputable section
namespace Rainbow1088

variable {α : Type} {d : ℕ}

/-- A symmetric label function gives distinct labels on distinct unordered edges. -/
def Rainbow (K : α → α → ℝ) (Y : Finset α) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ c ∈ Y, ∀ e ∈ Y, c ≠ e →
    K a b = K c e → (a = c ∧ b = e) ∨ (a = e ∧ b = c)

/-- Labels by real inner products. -/
def ker (V : α → Fin d → ℝ) (x y : α) : ℝ := ∑ i, V x i * V y i

theorem ker_comm (V : α → Fin d → ℝ) (x y : α) : ker V x y = ker V y x := by
  simp only [ker, mul_comm]

/-- A coordinate monomial evaluated at an indexed vector. -/
def mon (V : α → Fin d → ℝ) (x : α) (l : List (Fin d)) : ℝ :=
  (l.map (V x)).prod

variable [Fintype α]

/-- All moments of orders strictly below t vanish. -/
def Low (V : α → Fin d → ℝ) (w : α → ℝ) (t : ℕ) : Prop :=
  ∀ l : List (Fin d), l.length < t → ∑ x, w x * mon V x l = 0

/-- At least one coordinate moment of order t is nonzero. -/
def Top (V : α → Fin d → ℝ) (w : α → ℝ) (t : ℕ) : Prop :=
  ∃ l : List (Fin d), l.length = t ∧ (∑ x, w x * mon V x l) ≠ 0

end Rainbow1088
end

/-! A finite family of distinct points admits a nonzero first moment above the
degree cutoff when there are more points than monomials up to that cutoff. -/

noncomputable section
namespace Rainbow1088

variable {α : Type} {d : ℕ}

/-- The extra symbol represents a factor of one. -/
private def paddedCoord (V : α → Fin d → ℝ) (x : α) : Option (Fin d) → ℝ
  | none => 1
  | some i => V x i

/-- Evaluation vectors indexed by unordered products of exactly b padded factors. -/
private def momentRow (V : α → Fin d → ℝ) (b : ℕ) (x : α)
    (z : Sym (Option (Fin d)) b) : ℝ :=
  (z.val.map (paddedCoord V x)).prod

private theorem momentRow_covers (V : α → Fin d → ℝ) (b : ℕ)
    (l : List (Fin d)) (hl : l.length ≤ b) :
    ∃ z : Sym (Option (Fin d)) b, ∀ x, momentRow V b x z = mon V x l := by
  let p : List (Option (Fin d)) := l.map some ++ List.replicate (b - l.length) none
  have hp : p.length = b := by
    simp only [p, List.length_append, List.length_map, List.length_replicate]
    omega
  refine ⟨⟨↑p, by simpa using hp⟩, ?_⟩
  intro x
  change ((↑p : Multiset (Option (Fin d))).map (paddedCoord V x)).prod = mon V x l
  rw [Multiset.map_coe, Multiset.prod_coe]
  simp [p, List.map_map, Function.comp_def, paddedCoord, mon]

variable [Fintype α]

/-- Removing a support point by an affine factor preserves vanishing of
all moments. Injectivity lets the factor stay nonzero at any other point. -/
private theorem zero_of_all_moments (V : α → Fin d → ℝ)
    (hinj : Function.Injective V) (s : Finset α) :
    ∀ w : α → ℝ, (∀ x, x ∉ s → w x = 0) →
      (∀ l : List (Fin d), ∑ x, w x * mon V x l = 0) → ∀ x, w x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro w hw _ x
    exact hw x (by simp)
  | @insert a s _ ih =>
    intro w hw hall
    have hother (x : α) (hx : x ≠ a) : w x = 0 := by
      obtain ⟨i, hi⟩ : ∃ i, V x i ≠ V a i := by
        by_contra! he
        exact hx (hinj (funext he))
      let q : α → ℝ := fun y => w y * (V y i - V a i)
      have hs (y : α) (hy : y ∉ s) : q y = 0 := by
        by_cases he : y = a
        · simp [q, he]
        · have hz := hw y (by simp [he, hy])
          simp [q, hz]
      have hq (l : List (Fin d)) : ∑ y, q y * mon V y l = 0 := by
        calc
          _ = (∑ y, w y * mon V y (i :: l)) - V a i * ∑ y, w y * mon V y l := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro y _
            simp only [q, mon, List.map_cons, List.prod_cons]
            ring
          _ = 0 := by rw [hall, hall, mul_zero, sub_zero]
      exact (mul_eq_zero.mp (ih q hs hq x)).resolve_right (sub_ne_zero.mpr hi)
    intro x
    by_cases hx : x = a
    · subst x
      have hsum : ∑ y, w y = 0 := by simpa [mon] using hall []
      rw [Finset.sum_eq_single a (fun y _ hy => hother y hy) (by simp)] at hsum
      exact hsum
    · exact hother x hx

/-- Find weights whose first nonzero moment occurs strictly after degree b.
Counting the padded multisets gives the sharp monomial count by stars and bars. -/
theorem weights (V : α → Fin d → ℝ) (hinj : Function.Injective V)
    (b : ℕ) (h : (d + b).choose b < Fintype.card α) :
    ∃ w : α → ℝ, ∃ t : ℕ, b < t ∧ Low V w t ∧ Top V w t := by
  classical
  have hdep : ¬ LinearIndependent ℝ (momentRow V b) := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Sym.card_sym_eq_choose, Fintype.card_option,
        Fintype.card_fin, show d + 1 + b - 1 = d + b by omega] at hc
    exact (not_lt_of_ge hc) h
  obtain ⟨w, hw, a, ha⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hlow (l : List (Fin d)) (hl : l.length ≤ b) :
      ∑ x, w x * mon V x l = 0 := by
    obtain ⟨z, hz⟩ := momentRow_covers V b l hl
    have he := congrFun hw z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply] using he
  have hex : ∃ t : ℕ, Top V w t := by
    by_contra hn
    apply ha
    refine zero_of_all_moments V hinj Finset.univ w (by simp) ?_ a
    intro l
    by_contra hne
    exact hn ⟨l.length, l, rfl, hne⟩
  refine ⟨w, Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · obtain ⟨l, hl, hn⟩ := Nat.find_spec hex
    exact lt_of_not_ge fun ht => hn (hlow l (hl.le.trans ht))
  · intro l hl
    by_contra hn
    exact Nat.find_min hex hl ⟨l, rfl, hn⟩

end Rainbow1088
end

/-!
A polynomial moment argument over a finite real point set.
The degree tests below use signed sums so that only the top-degree part
of each filter matters. No formal multivariate polynomial machinery is needed.
-/
noncomputable section
namespace Rainbow1088
open Finset

variable {α : Type} {d : ℕ} {V : α → Fin d → ℝ}

@[simp] theorem mon_nil (V : α → Fin d → ℝ) (x : α) :
    mon V x [] = 1 := by simp [mon]

@[simp] theorem mon_cons (V : α → Fin d → ℝ) (x : α) (i : Fin d) (l : List (Fin d)) :
    mon V x (i :: l) = V x i * mon V x l := by simp [mon]

@[simp] theorem mon_append (V : α → Fin d → ℝ) (x : α) (l s : List (Fin d)) :
    mon V x (l ++ s) = mon V x l * mon V x s := by simp [mon]

variable [Fintype α] {m n : ℕ} {w f g f' g' : α → ℝ}

/-- A bound on the degree of a function on the indexed points. -/
def Deg (V : α → Fin d → ℝ) (m : ℕ) (f : α → ℝ) : Prop :=
  ∀ w, Low V w (m+1) → ∑ x, w x * f x = 0

/-- The two functions have degree at most m and agree modulo terms of lower degree. -/
structure Lead (V : α → Fin d → ℝ) (m : ℕ) (f g : α → ℝ) : Prop where
  left : Deg V m f
  right : Deg V m g
  congr : ∀ w, Low V w m → ∑ x, w x * f x = ∑ x, w x * g x

theorem Low.mono (hw : Low V w n) (h : m ≤ n) : Low V w m :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

theorem Low.mul_deg (hw : Low V w (m+n)) (hf : Deg V m f) :
    Low V (fun x => w x * f x) n := by
  intro l hl
  have h : Low V (fun x => w x * mon V x l) (m+1) := by
    intro s hs
    have hls := hw (l ++ s) (by rw [List.length_append]; omega)
    simpa only [mon_append, mul_assoc] using hls
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hf _ h

theorem Deg.mul (hf : Deg V m f) (hg : Deg V n g) :
    Deg V (m+n) (fun x => f x * g x) := by
  intro u hu
  rw [Nat.add_assoc] at hu
  simpa only [mul_assoc] using hg _ (hu.mul_deg hf)

theorem Lead.mul (h : Lead V m f g) (k : Lead V n f' g') :
    Lead V (m+n) (fun x => f x * f' x) (fun x => g x * g' x) := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, ?_⟩
  intro u hu
  have hm : Low V u (n+m) := by rwa [Nat.add_comm]
  have e₁ := h.congr _ (hm.mul_deg k.left)
  have e₂ := k.congr _ (hu.mul_deg h.right)
  calc
    _ = ∑ x, u x * (g x * f' x) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using e₁
    _ = _ := by simpa only [mul_assoc] using e₂

theorem lead_one (V : α → Fin d → ℝ) : Lead V 0 (fun _ => 1) (fun _ => 1) := by
  have h : Deg V 0 (fun _ => 1) := by
    intro u hu
    simpa only [mon_nil] using hu [] (by simp)
  exact ⟨h,h,fun _ _ => rfl⟩

theorem Lead.pow (h : Lead V m f g) (r : ℕ) :
    Lead V (r*m) (fun x => (f x)^r) (fun x => (g x)^r) := by
  induction r with
  | zero => simpa using lead_one V
  | succ r ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul h

theorem deg_ker (V : α → Fin d → ℝ) (a : α) : Deg V 1 (fun x => ker V x a) := by
  intro u hu
  simp only [ker, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have h : (∑ x, u x * V x i) = 0 := by simpa using hu [i] (by simp)
  simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul]

theorem lead_ker (V : α → Fin d → ℝ) (a : α) :
    Lead V 1 (fun x => ker V x a) (fun x => ker V x a) :=
  ⟨deg_ker V a,deg_ker V a,fun _ _ => rfl⟩

theorem lead_shift (V : α → Fin d → ℝ) (a : α) (r : ℝ) :
    Lead V 1 (fun x => ker V x a - r) (fun x => ker V x a) := by
  have e : ∀ u, Low V u 1 →
      (∑ x, u x * (ker V x a - r)) = ∑ x, u x * ker V x a := by
    intro u h
    have s : (∑ x, u x) = 0 := by simpa using h [] (by simp)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, s, zero_mul, sub_zero]
  refine ⟨?_, deg_ker V a, e⟩
  intro u hu
  exact (e _ (hu.mono (by decide))).trans (deg_ker V a _ hu)

theorem lead_diff (V : α → Fin d → ℝ) (a b : α) :
    Lead V 1 (fun x => ker V x a - ker V x b) (fun x => ker V x a - ker V x b) := by
  have h : Deg V 1 (fun x => ker V x a - ker V x b) := by
    intro u hu
    simp only [mul_sub, Finset.sum_sub_distrib, deg_ker V a _ hu, deg_ker V b _ hu, sub_self]
  exact ⟨h,h,fun _ _ => rfl⟩

theorem lead_power (V : α → Fin d → ℝ) (a : α) (r : ℕ) :
    Lead V r (fun x => ker V x a ^ r) (fun x => ker V x a ^ r) := by
  simpa only [Nat.mul_one] using (lead_ker V a).pow r

/-- Quadratic form of the q-fold tensor-power kernel. -/
def energy (V : α → Fin d → ℝ) (w : α → ℝ) (q : ℕ) :=
  ∑ x, ∑ z, w x * w z * (ker V x z)^q

theorem energy_zero (V : α → Fin d → ℝ) (w : α → ℝ) :
    energy V w 0 = (∑ x, w x)^2 := by
  simp only [energy, pow_zero, mul_one, ← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem energy_succ (V : α → Fin d → ℝ) (w : α → ℝ) (q : ℕ) :
    energy V w (q+1) = ∑ i, energy V (fun x => w x * V x i) q := by
  unfold energy
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [pow_succ, ← mul_assoc]
  unfold ker
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem energy_nonneg (V : α → Fin d → ℝ) (w : α → ℝ) (q : ℕ) :
    0 ≤ energy V w q := by
  induction q generalizing w with
  | zero => rw [energy_zero]; exact sq_nonneg _
  | succ q ih =>
    rw [energy_succ]
    exact Finset.sum_nonneg (fun _ _ => ih _)

theorem energy_pos (ht : Top V w n) : 0 < energy V w n := by
  obtain ⟨l, rfl, hl⟩ := ht
  induction l generalizing w with
  | nil =>
    rw [List.length_nil, energy_zero]
    exact sq_pos_of_ne_zero (by simpa using hl)
  | cons i l ih =>
    rw [List.length_cons, energy_succ]
    have h := ih (w := fun x => w x * V x i) (by simpa only [mon_cons, mul_assoc] using hl)
    exact lt_of_lt_of_le h (Finset.single_le_sum
      (f := fun i => energy V (fun x => w x * V x i) l.length)
      (fun _ _ => energy_nonneg _ _ _) (Finset.mem_univ i))

theorem sum_power_top (hw : Low V w n) (a : α) (e : (∑ x, w x * (ker V x a)^n) ≠ 0) :
    Top V w n := by
  by_contra h
  have hlow : Low V w (n+1) := by
    intro l hl
    by_cases hn : l.length = n
    · by_contra hc
      exact h ⟨l, hn, hc⟩
    · exact hw l (by omega)
  exact e ((lead_power V a n).left w hlow)

end Rainbow1088
end

/-!
For a list of anchors, form a product that vanishes at every point that
cannot be appended. The homogeneous part admits a simple recurrence.
-/
noncomputable section
namespace Rainbow1088
open scoped Classical

variable {α : Type} {d : ℕ}

/-- Inner products for the old edges, with multiplicity. -/
def labels (V : α → Fin d → ℝ) : List α → List ℝ
  | [] => []
  | a :: Y => Y.map (ker V a) ++ labels V Y

/-- With one anchor its self-product is the only forbidden label. -/
def banned (V : α → Fin d → ℝ) (Y : List α) : List ℝ :=
  match Y with
  | [a] => [ker V a a]
  | _ => labels V Y

def shifted (V : α → Fin d → ℝ) (a : α) (B : List ℝ) (x : α) : ℝ :=
  (B.map (fun r => ker V x a - r)).prod

def distinctTerms (V : α → Fin d → ℝ) (a : α) (Y : List α) (x : α) : ℝ :=
  (Y.map (fun b => ker V x a - ker V x b)).prod

def filt (V : α → Fin d → ℝ) (L : ℕ) (B : List ℝ) : List α → α → ℝ
  | [], _ => 1
  | a :: Y, x =>
    filt V L B Y x * (shifted V a B x * ker V x a ^ (L - B.length)) *
      distinctTerms V a Y x

def W (V : α → Fin d → ℝ) (L : ℕ) (Y : List α) : α → ℝ := filt V L [] Y

def cost (L j : ℕ) : ℕ := j * L + j.choose 2

variable {V : α → Fin d → ℝ} {Y : List α} {B : List ℝ} {L : ℕ}

theorem W_cons (V : α → Fin d → ℝ) (L : ℕ) (z : α) (Y : List α) (x : α) :
    W V L (z :: Y) x = W V L Y x * (ker V x z)^L * distinctTerms V z Y x := by
  simp [W, filt, shifted]

theorem cost_succ (L j : ℕ) : cost L (j+1) = cost L j + L + j := by
  rw [cost, cost, Nat.succ_mul, Nat.choose_succ_succ, Nat.choose_one_right]
  change j * L + L + (j + j.choose 2) = _
  omega

theorem labels_length (V : α → Fin d → ℝ) (Y : List α) :
    (labels V Y).length = Y.length.choose 2 := by
  induction Y with
  | nil => simp [labels]
  | cons a Y ih =>
    rw [labels, List.length_append, List.length_map, ih, List.length_cons,
        Nat.choose_succ_succ, Nat.choose_one_right]

theorem mem_labels (V : α → Fin d → ℝ) {x y : α} (hx : x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y) :
    ker V x y ∈ labels V Y := by
  induction Y with
  | nil => simp at hx
  | cons a Y ih =>
    rw [labels, List.mem_append]
    rcases List.mem_cons.mp hx with h | h
    · subst x
      have h' := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      exact Or.inl (List.mem_map.mpr ⟨y, h', rfl⟩)
    rcases List.mem_cons.mp hy with h' | h'
    · subst y
      exact Or.inl (List.mem_map.mpr ⟨x, h, ker_comm V a x⟩)
    exact Or.inr (ih h h')

theorem mem_banned (V : α → Fin d → ℝ) {x y : α} (hx : x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y) :
    ker V x y ∈ banned V Y := by
  match Y with
  | [] => simp at hx
  | [a] => simp at hx hy; exact False.elim (hne (hx.trans hy.symm))
  | a :: b :: Y => exact mem_labels V hx hy hne

theorem banned_length (V : α → Fin d → ℝ) (Y : List α)
    (hL : 1 ≤ L) (h : Y.length.choose 2 ≤ L) : (banned V Y).length ≤ L := by
  match Y with
  | [] => simp [banned, labels]
  | [a] => exact hL
  | a :: b :: Y =>
    change (labels V (a :: b :: Y)).length ≤ L
    rw [labels_length]
    exact h

section
variable [Fintype α]

theorem lead_shifted (V : α → Fin d → ℝ) (a : α) (B : List ℝ) :
    Lead V B.length (fun x => shifted V a B x) (fun x => (ker V x a)^B.length) := by
  induction B with
  | nil => simpa [shifted] using lead_one V
  | cons r B ih =>
    have h := (lead_shift V a r).mul ih
    simpa only [shifted, List.map_cons, List.prod_cons, List.length_cons,
      Nat.add_comm 1, pow_succ'] using h

theorem lead_distinct (V : α → Fin d → ℝ) (a : α) (Y : List α) :
    Lead V Y.length (fun x => distinctTerms V a Y x) (fun x => distinctTerms V a Y x) := by
  induction Y with
  | nil => simpa [distinctTerms] using lead_one V
  | cons b Y ih =>
    simpa only [distinctTerms, List.map_cons, List.prod_cons, List.length_cons,
      Nat.add_comm 1] using (lead_diff V a b).mul ih

theorem lead_filt (V : α → Fin d → ℝ) (L : ℕ) (B : List ℝ) (Y : List α)
    (hB : B.length ≤ L) : Lead V (cost L Y.length) (filt V L B Y) (W V L Y) := by
  induction Y with
  | nil => simpa [filt, W, cost] using lead_one V
  | cons a Y ih =>
    have h := (lead_shifted V a B).mul (lead_power V a (L-B.length))
    simp only [← pow_add, Nat.add_sub_of_le hB] at h
    have h' := (ih.mul h).mul (lead_distinct V a Y)
    rw [List.length_cons, cost_succ]
    have hlow : filt V L B (a :: Y) =
        fun x => filt V L B Y x * (shifted V a B x * ker V x a ^ (L - B.length)) *
          distinctTerms V a Y x := by funext x; rw [filt]
    have hhigh : W V L (a :: Y) =
        fun x => W V L Y x * ker V x a ^ L * distinctTerms V a Y x :=
      funext (W_cons V L a Y)
    rw [hlow, hhigh]
    exact h'

/-- In the variable z, all leading terms of these differences are the same. -/
theorem lead_swap (V : α → Fin d → ℝ) (x : α) (Y : List α) :
    Lead V Y.length (fun z => distinctTerms V z Y x) (fun z => ker V x z ^ Y.length) := by
  induction Y with
  | nil => simpa [distinctTerms] using lead_one V
  | cons a Y ih =>
    have h : Lead V 1 (fun z => ker V x z - ker V x a) (fun z => ker V x z) := by
      have hk : ker V x = fun z => ker V z x := funext (ker_comm V x)
      simp only [hk]
      exact lead_shift V x (ker V a x)
    simpa only [distinctTerms, List.map_cons, List.prod_cons, List.length_cons,
      Nat.add_comm 1, pow_succ'] using h.mul ih

end
end Rainbow1088
end

/-! A nonzero value of the filter gives a rainbow extension. -/

noncomputable section
namespace Rainbow1088
open scoped Classical

variable {α : Type} {d : ℕ} {V : α → Fin d → ℝ} {Y : List α}
    {B : List ℝ} {L : ℕ} {z : α}

theorem filt_avoids (h : filt V L B Y z ≠ 0) {a : α} (ha : a ∈ Y) :
    ker V z a ∉ B := by
  induction Y with
  | nil => simp at ha
  | cons b Y ih =>
    rw [filt] at h
    have h₁ := left_ne_zero_of_mul h
    rcases List.mem_cons.mp ha with rfl | ha
    · intro hr
      have h₂ := left_ne_zero_of_mul (right_ne_zero_of_mul h₁)
      exact h₂ (List.prod_eq_zero (List.mem_map.mpr ⟨_, hr, sub_self _⟩))
    · exact ih (left_ne_zero_of_mul h₁) ha

theorem filt_inj (h : filt V L B Y z ≠ 0) {a b : α} (ha : a ∈ Y) (hb : b ∈ Y)
    (he : ker V z a = ker V z b) : a = b := by
  induction Y with
  | nil => simp at ha
  | cons c Y ih =>
    rw [filt] at h
    have hd := right_ne_zero_of_mul h
    have neq {u : α} (hu : u ∈ Y) : ker V z c ≠ ker V z u := by
      intro heq
      exact hd (List.prod_eq_zero (List.mem_map.mpr ⟨u, hu, sub_eq_zero.mpr heq⟩))
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · exact ha.trans hb.symm
    · exact False.elim (neq hb (ha ▸ he))
    · exact False.elim (neq ha (hb ▸ he.symm))
    · exact ih (left_ne_zero_of_mul (left_ne_zero_of_mul h)) ha hb

theorem fresh (h : filt V L (banned V Y) Y z ≠ 0) (hY : Y.Nodup) : z ∉ Y := by
  intro hz
  cases Y with
  | nil => simp at hz
  | cons a Y =>
    cases Y with
    | nil =>
      have he : z = a := by simpa using hz
      subst z
      exact filt_avoids h hz (by simp [banned])
    | cons b Y =>
      have ha : a ∈ a :: b :: Y := by simp
      have hb : b ∈ a :: b :: Y := by simp
      have hab : a ≠ b := fun hab => (List.nodup_cons.mp hY).1 (by simp [hab])
      by_cases hza : z = a
      · exact filt_avoids h hb (mem_banned V hz hb (hza ▸ hab : z ≠ b))
      · exact filt_avoids h ha (mem_banned V hz ha hza)

theorem rainbow_cons (hr : Rainbow (ker V) Y.toFinset)
    (h : filt V L (banned V Y) Y z ≠ 0) :
    Rainbow (ker V) (z :: Y).toFinset := by
  have sep {a b c : α} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (hbc : b ≠ c) :
      ker V z a ≠ ker V b c := by
    intro he
    exact filt_avoids h ha (he.symm ▸ mem_banned V hb hc hbc)
  intro a ha b hb hab c hc e he hce hke
  simp only [List.mem_toFinset, List.mem_cons] at ha hb hc he
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
    rcases hc with rfl | hc <;> rcases he with rfl | he <;> try contradiction
  · exact Or.inl ⟨rfl, filt_inj h hb he hke⟩
  · rw [ker_comm V c] at hke
    exact Or.inr ⟨rfl, filt_inj h hb hc hke⟩
  · exact False.elim (sep hb hc he hce hke)
  · rw [ker_comm V a] at hke
    exact Or.inr ⟨filt_inj h ha he hke, rfl⟩
  · exact Or.inl ⟨filt_inj h ha hc ((ker_comm V _ _).trans
      (hke.trans (ker_comm V _ _))), rfl⟩
  · exact False.elim (sep ha hc he hce ((ker_comm V _ _).trans hke))
  · exact False.elim (sep he ha hb hab hke.symm)
  · exact False.elim (sep hc ha hb hab ((ker_comm V _ _).trans hke.symm))
  · exact hr _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb) hab
      _ (List.mem_toFinset.mpr hc) _ (List.mem_toFinset.mpr he) hce hke

end Rainbow1088

end

/-!
The main identity. If a list of j anchors has a nonzero weighted top
moment, there is a new point passing the filter and leaving a nonzero
top moment for the extended list.
-/
noncomputable section
namespace Rainbow1088
open Finset

variable {α : Type} [Fintype α] {d : ℕ} {V : α → Fin d → ℝ}
    {w : α → ℝ} {L r t : ℕ} {Y : List α} {B : List ℝ}

theorem lead_mon (V : α → Fin d → ℝ) (l : List (Fin d)) :
    Lead V l.length (fun x => mon V x l) (fun x => mon V x l) := by
  have h : Deg V l.length (fun x => mon V x l) :=
    fun u hu => hu l (Nat.lt_succ_self _)
  exact ⟨h,h,fun _ _ => rfl⟩

theorem final_point (hB : B.length ≤ L)
    (hw : Low V w (cost L Y.length + r))
    (ht : Top V (fun x => w x * W V L Y x) r) :
    ∃ z, filt V L B Y z ≠ 0 := by
  obtain ⟨l, rfl, hl⟩ := ht
  have e := ((lead_filt V L B Y hB).mul (lead_mon V l)).congr w hw
  by_contra hn
  have hzero (z : α) : filt V L B Y z = 0 := by
    by_contra hc
    exact hn ⟨z,hc⟩
  apply hl
  simp only [mul_assoc] at *
  rw [← e]
  simp [hzero]

private theorem inner_step (hB : B.length ≤ L)
    (hw : Low V w (cost L Y.length + (L + Y.length + r))) (x : α) :
    (∑ z, w z * ((filt V L B Y z * ker V x z ^ (L+r)) * distinctTerms V z Y x)) =
       ∑ z, (w z * W V L Y z) * ker V x z ^ (L+Y.length+r) := by
  have hpow : Lead V (L+r) (fun z => ker V x z ^ (L+r)) (fun z => ker V x z ^ (L+r)) := by
    have h : ker V x = fun z => ker V z x := funext (ker_comm V x)
    rw [h]
    exact lead_power V x _
  have hlow : Low V w (cost L Y.length + (L+r) + Y.length) := by
    rw [show cost L Y.length + (L+r) + Y.length = cost L Y.length + (L+Y.length+r) by omega]
    exact hw
  rw [(((lead_filt V L B Y hB).mul hpow).mul (lead_swap V x Y)).congr w hlow]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [mul_assoc (W V L Y z), ← pow_add, show L+r+Y.length=L+Y.length+r by omega, mul_assoc]

theorem moment_identity (hB : B.length ≤ L)
    (hw : Low V w (cost L Y.length + (L + Y.length + r))) :
    energy V (fun x => w x * W V L Y x) (L+Y.length+r) =
      ∑ z, w z * filt V L B Y z *
        ∑ x, w x * W V L (z :: Y) x * ker V x z ^ r := by
  unfold energy
  simp only [Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  have h := congrArg (fun (v : ℝ) => (w x * W V L Y x) * v) (inner_step hB hw x).symm
  simp only [Finset.mul_sum] at h
  simp only [← mul_assoc] at h ⊢
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [W_cons, pow_add]
  ring

theorem advance (hB : B.length ≤ L)
    (hw : Low V w (cost L Y.length + (L + Y.length + r)))
    (ht : Top V (fun x => w x * W V L Y x) (L+Y.length+r)) :
    ∃ z, filt V L B Y z ≠ 0 ∧ Top V (fun x => w x * W V L (z :: Y) x) r := by
  have hne := (energy_pos ht).ne'
  rw [moment_identity hB hw] at hne
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨z, right_ne_zero_of_mul (left_ne_zero_of_mul hz), ?_⟩
  have hlow : Low V w (cost L (z :: Y).length + r) := by
    rw [List.length_cons, cost_succ, show cost L Y.length + L + Y.length + r =
        cost L Y.length + (L + Y.length + r) by omega]
    exact hw
  exact sum_power_top
    (hlow.mul_deg (lead_filt V L [] (z :: Y) (by simp)).right) z (right_ne_zero_of_mul hz)

end Rainbow1088
end

/-! A permutation double count for collisions of symmetric labels. -/
noncomputable section
open scoped Classical
open Finset

namespace Rainbow1088
variable {α : Type} [Fintype α]

/-- For a pair of edges, vary an endpoint i which is absent from the second edge.
Precomposition by a transposition changes its image without changing the three
other images. The second edge can share j with the first edge. -/
private theorem fixed_edges_bound
    (K : α → α → ℝ) (symm : ∀ x y, K x y = K y x) (B : ℕ)
    (hclass : ∀ a : α, ∀ r : ℝ,
      (Finset.univ.filter (fun x => x ≠ a ∧ K a x = r)).card ≤ B)
    (i j k l : α) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter
      (fun σ => K (σ i) (σ j) = K (σ k) (σ l))).card * (Fintype.card α - 3)
      ≤ Fintype.card (Equiv.Perm α) * B := by
  let D : Finset α := Finset.univ \ {j, k, l}
  have hD : Fintype.card α - 3 ≤ D.card := by
    have ht : ({j,k,l} : Finset α).card ≤ 3 := by
      have h1 := card_insert_le j ({k,l} : Finset α)
      have h2 := card_insert_le k ({l} : Finset α)
      rw [card_singleton] at h2
      omega
    dsimp [D]
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    exact Nat.sub_le_sub_left ht _
  let f (σ : Equiv.Perm α) (x : α) : ℕ :=
    if K (σ x) (σ j) = K (σ k) (σ l) then 1 else 0
  have swap_sum (u : α) (hu : u ∈ D) :
      (∑ σ : Equiv.Perm α, f σ i) = ∑ σ : Equiv.Perm α, f σ u := by
    have hu' : u ≠ j ∧ u ≠ k ∧ u ≠ l := by
      simpa [D] using hu
    let E : Equiv.Perm (Equiv.Perm α) :=
      { toFun := fun σ => (Equiv.swap i u).trans σ
        invFun := fun σ => (Equiv.swap i u).trans σ
        left_inv := by
          intro σ
          ext x
          simp only [Equiv.trans_apply, Equiv.swap_apply_self]
        right_inv := by
          intro σ
          ext x
          simp only [Equiv.trans_apply, Equiv.swap_apply_self] }
    refine Fintype.sum_equiv E _ _ ?_
    intro σ
    change f σ i = f ((Equiv.swap i u).trans σ) u
    simp only [f, Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hij.symm hu'.1.symm,
      Equiv.swap_apply_of_ne_of_ne hik.symm hu'.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne hil.symm hu'.2.2.symm]
  have row (σ : Equiv.Perm α) : (∑ u ∈ D, f σ u) ≤ B := by
    simp only [f, Finset.sum_boole, Nat.cast_id]
    refine le_trans ?_ (hclass (σ j) (K (σ k) (σ l)))
    refine Finset.card_le_card_of_injOn σ ?_ σ.injective.injOn
    intro u hu
    obtain ⟨hud,heq⟩ := mem_filter.mp hu
    have huj : u ≠ j := by
      intro h
      exact (mem_sdiff.mp hud).2 (by simp [h])
    exact mem_filter.mpr ⟨mem_univ _, σ.injective.ne huj, (symm _ _).trans heq⟩
  calc
    _ ≤ ((Finset.univ : Finset (Equiv.Perm α)).filter
          (fun σ => K (σ i) (σ j) = K (σ k) (σ l))).card * D.card :=
      Nat.mul_le_mul_left _ hD
    _ = ∑ u ∈ D, ∑ σ : Equiv.Perm α, f σ i := by
      simp [f, Nat.mul_comm]
    _ = ∑ u ∈ D, ∑ σ : Equiv.Perm α, f σ u :=
      sum_congr rfl swap_sum
    _ = ∑ σ : Equiv.Perm α, ∑ u ∈ D, f σ u := sum_comm
    _ ≤ ∑ _σ : Equiv.Perm α, B := sum_le_sum fun σ _ => row σ
    _ = _ := by simp

/-- Twice the label on a two-element set. This avoids choosing orientations. -/
private def twiceLabel (K : α → α → ℝ) (σ : Equiv.Perm α) (e : Finset α) : ℝ :=
  ∑ x ∈ e, ∑ y ∈ e, if x = y then 0 else K (σ x) (σ y)

omit [Fintype α] in
private theorem twiceLabel_pair
    (K : α → α → ℝ) (symm : ∀ x y, K x y = K y x)
    (σ : Equiv.Perm α) {i j : α} (hij : i ≠ j) :
    twiceLabel K σ {i,j} = 2 * K (σ i) (σ j) := by
  simp only [twiceLabel, sum_pair hij, if_true, if_neg hij, if_neg hij.symm]
  rw [symm (σ j) (σ i)]
  ring

private def collision (K : α → α → ℝ) (σ : Equiv.Perm α)
    (P : Finset (Finset α)) : Prop :=
  ∀ e ∈ P, ∀ g ∈ P, twiceLabel K σ e = twiceLabel K σ g

private theorem pair_bound
    (K : α → α → ℝ) (symm : ∀ x y, K x y = K y x) (B : ℕ)
    (hclass : ∀ a : α, ∀ r : ℝ,
      (Finset.univ.filter (fun x => x ≠ a ∧ K a x = r)).card ≤ B)
    (S : Finset α) (P : Finset (Finset α))
    (hP : P ∈ (S.powersetCard 2).powersetCard 2) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter
      (fun σ => collision K σ P)).card * (Fintype.card α - 3)
      ≤ Fintype.card (Equiv.Perm α) * B := by
  obtain ⟨hsub,h2⟩ := mem_powersetCard.mp hP
  obtain ⟨e,g,hne,rfl⟩ := card_eq_two.mp h2
  have he := (mem_powersetCard.mp (hsub (by simp : e ∈ ({e,g} : Finset (Finset α))))).2
  have hg := (mem_powersetCard.mp (hsub (by simp : g ∈ ({e,g} : Finset (Finset α))))).2
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
  obtain ⟨k,l,hkl,rfl⟩ := card_eq_two.mp hg
  have eq (σ : Equiv.Perm α)
      (hc : collision K σ ({{i,j},{k,l}} : Finset (Finset α))) :
      K (σ i) (σ j) = K (σ k) (σ l) := by
    have hh := hc {i,j} (by simp) {k,l} (by simp)
    rw [twiceLabel_pair K symm σ hij, twiceLabel_pair K symm σ hkl] at hh
    linarith
  by_cases hi : i ∈ ({k,l} : Finset α)
  · have hj : j ∉ ({k,l} : Finset α) := by
      intro h
      apply hne
      apply eq_of_subset_of_card_le
      · exact insert_subset hi (singleton_subset_iff.mpr h)
      · rw [card_pair hkl, card_pair hij]
    have hj' : j ≠ k ∧ j ≠ l := by simpa using hj
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      (fixed_edges_bound K symm B hclass j i k l hij.symm hj'.1 hj'.2)
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, (symm _ _).trans (eq σ (mem_filter.mp hσ).2)⟩
  · have hi' : i ≠ k ∧ i ≠ l := by simpa using hi
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      (fixed_edges_bound K symm B hclass i j k l hij hi'.1 hi'.2)
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, eq σ (mem_filter.mp hσ).2⟩

omit [Fintype α] in
/-- Each permutation whose image of S fails the rainbow condition gives a colliding
pair of edges in S. -/
private theorem covered
    (K : α → α → ℝ) (symm : ∀ x y, K x y = K y x)
    (S : Finset α) (σ : Equiv.Perm α)
    (hno : ¬ Rainbow K (S.image σ)) :
    ∃ P ∈ (S.powersetCard 2).powersetCard 2, collision K σ P := by
  by_contra h
  apply hno
  intro a ha b hb hab c hc e he hce hlabel
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  have hij : i ≠ j := fun h' => hab (congrArg σ h')
  have hkl : k ≠ l := fun h' => hce (congrArg σ h')
  by_cases hpair : ({i,j} : Finset α) = {k,l}
  · have hi' : i = k ∨ i = l := by
      have hm : i ∈ ({k,l} : Finset α) := by rw [← hpair]; simp
      simpa using hm
    have hj' : j = k ∨ j = l := by
      have hm : j ∈ ({k,l} : Finset α) := by rw [← hpair]; simp
      simpa using hm
    rcases hi' with hik | hil <;> rcases hj' with hjk | hjl
    · exact False.elim (hij (hik.trans hjk.symm))
    · exact Or.inl ⟨congrArg σ hik, congrArg σ hjl⟩
    · exact Or.inr ⟨congrArg σ hil, congrArg σ hjk⟩
    · exact False.elim (hij (hil.trans hjl.symm))
  · exfalso
    apply h
    have h1 : ({i,j} : Finset α) ∈ S.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hj), card_pair hij⟩
    have h2 : ({k,l} : Finset α) ∈ S.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset hk (singleton_subset_iff.mpr hl), card_pair hkl⟩
    refine ⟨{{i,j},{k,l}},
      mem_powersetCard.mpr ⟨insert_subset h1 (singleton_subset_iff.mpr h2), card_pair hpair⟩, ?_⟩
    have hcost : twiceLabel K σ {i,j} = twiceLabel K σ {k,l} := by
      rw [twiceLabel_pair K symm σ hij, twiceLabel_pair K symm σ hkl, hlabel]
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hcost
    · exact hcost.symm
    · rfl

/-- If each vertex is incident to at most B edges of each label, the absence of
a rainbow n-set bounds the total number of vertices. Count all permutations
of the vertices and sum the collision bound over unordered pairs of edges. -/
theorem counting_bound (K : α → α → ℝ) (symm : ∀ x y, K x y = K y x)
    (n B : ℕ) (hn : 3 ≤ n) (hB : 1 ≤ B)
    (hclass : ∀ a : α, ∀ r : ℝ,
      (Finset.univ.filter (fun x => x ≠ a ∧ K a x = r)).card ≤ B)
    (hno : ∀ Y : Finset α, Y.card = n → ¬ Rainbow K Y) :
    Fintype.card α ≤ 3 + (n.choose 2).choose 2 * B := by
  have choose : ∀ t : ℕ, 3 ≤ t → t ≤ t.choose 2 := by
    intro t ht
    rw [Nat.choose_two_right]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (Nat.mul_le_mul_left t (by omega))
  by_cases hsize : n ≤ Fintype.card α
  · obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := Finset.univ) (n := n) (by simpa using hsize)
    let C := (S.powersetCard 2).powersetCard 2
    have hC : C.card = (n.choose 2).choose 2 := by simp [C, card_powersetCard, hS]
    let F (σ : Equiv.Perm α) (P : Finset (Finset α)) : ℕ := if collision K σ P then 1 else 0
    have row (σ : Equiv.Perm α) : 1 ≤ ∑ P ∈ C, F σ P := by
      have hnR := hno (S.image σ) ((card_image_of_injective S σ.injective).trans hS)
      obtain ⟨P,hP,hc⟩ := covered K symm S σ hnR
      simp only [F, sum_boole, Nat.cast_id]
      exact Finset.card_pos.mpr ⟨P, mem_filter.mpr ⟨hP,hc⟩⟩
    have col (P : Finset (Finset α)) (hP : P ∈ C) :
        (∑ σ : Equiv.Perm α, F σ P) * (Fintype.card α - 3) ≤ Fintype.card (Equiv.Perm α) * B := by
      simp only [F, sum_boole, Nat.cast_id]
      exact pair_bound K symm B hclass S P hP
    have hle : Fintype.card (Equiv.Perm α) * (Fintype.card α - 3) ≤
        Fintype.card (Equiv.Perm α) * ((n.choose 2).choose 2 * B) := by
      calc
        _ = (∑ _σ : Equiv.Perm α, (1 : ℕ)) * (Fintype.card α - 3) := by simp
        _ ≤ (∑ σ : Equiv.Perm α, ∑ P ∈ C, F σ P) * (Fintype.card α - 3) :=
          Nat.mul_le_mul_right _ (sum_le_sum fun σ _ => row σ)
        _ = ∑ P ∈ C, (∑ σ : Equiv.Perm α, F σ P) * (Fintype.card α - 3) := by
          rw [sum_comm, sum_mul]
        _ ≤ ∑ _P ∈ C, Fintype.card (Equiv.Perm α) * B := sum_le_sum col
        _ = _ := by rw [sum_const, hC, smul_eq_mul]; ring
    have h := Nat.le_of_mul_le_mul_left hle (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm α))
    omega
  · have hn1 := choose n hn
    have hn2 := choose (n.choose 2) (hn.trans hn1)
    have hp := Nat.le_mul_of_pos_right ((n.choose 2).choose 2) hB
    omega

end Rainbow1088
end

/-! Passing from distance colours to the Gram matrix of a translated sphere. -/
noncomputable section
open Classical

namespace Rainbow1088

/-- A rainbow set remains rainbow when its images have no new label equalities. -/
private theorem rainbow_image {α β : Type} [DecidableEq β]
    (f : α → β) (K : α → α → ℝ) (L : β → β → ℝ)
    (Y : Finset α) (hY : Rainbow K Y)
    (hKL : ∀ a b c e, L (f a) (f b) = L (f c) (f e) → K a b = K c e) :
    Rainbow L (Y.image f) := by
  intro a ha b hb hab c hc e he hce heq
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  have h₁ : a' ≠ b' := fun h => hab (congrArg f h)
  have h₂ : c' ≠ e' := fun h => hce (congrArg f h)
  rcases hY a' ha' b' hb' h₁ c' hc' e' he' h₂ (hKL _ _ _ _ heq) with h | h
  · exact Or.inl ⟨congrArg f h.1, congrArg f h.2⟩
  · exact Or.inr ⟨congrArg f h.1, congrArg f h.2⟩

/-- Squared Euclidean distance in real coordinates. -/
def sqDistance {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, (x i - y i)^2

theorem sqDistance_comm {d : ℕ} (x y : Fin d → ℝ) :
    sqDistance x y = sqDistance y x := by
  unfold sqDistance
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- On a common sphere, an equality of squared distances gives an equality of
the inner products of the translated points. No division by the radius is needed. -/
private theorem sphere_labels {d : ℕ} {α : Type}
    (f : α → Fin d → ℝ) (o : Fin d → ℝ)
    (r : ℝ) (hr : ∀ a, sqDistance o (f a) = r) (a b c e : α)
    (heq : sqDistance (f a) (f b) = sqDistance (f c) (f e)) :
    ker (fun x i => (f x - o) i) a b = ker (fun x i => (f x - o) i) c e := by
  have hsq (x y : α) :
      sqDistance (f x) (f y) =
        r + r - 2 * ker (fun t i => (f t - o) i) x y := by
    calc
      _ = sqDistance o (f x) + sqDistance o (f y) -
          2 * ker (fun t i => (f t - o) i) x y := by
        unfold sqDistance ker
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.sub_apply]
        ring
      _ = _ := by rw [hr x, hr y]
  rw [hsq, hsq] at heq
  linarith

/-- Specializing an abstract finite type to a subtype may change the
decidability instance used by a filter. The resulting set is unchanged. -/
private theorem filter_bound {α : Type} (s : Finset α) (p : α → Prop)
    (B : ℕ) {f g : DecidablePred p} :
    (@Finset.filter α p f s).card ≤ B → (@Finset.filter α p g s).card ≤ B := by
  cases Subsingleton.elim f g
  exact id

/-- The polynomial interpolation bound on each sphere and the elementary
collision count together yield the Euclidean distinct-distance theorem. -/
theorem geometry {d n : ℕ} (hn : 3 ≤ n)
    (X : Finset (Fin d → ℝ))
    (hsphere : ∀ {α : Type} [Fintype α] (V : α → Fin d → ℝ),
      Function.Injective V →
      (∀ Y : Finset α, Y.card = n → ¬ Rainbow (ker V) Y) →
      Fintype.card α ≤ (d + (n*((n-1).choose 2)-1)).choose (n*((n-1).choose 2)-1))
    (hcount : ∀ {α : Type} [Fintype α] (K : α → α → ℝ),
      (∀ x y, K x y = K y x) → ∀ n B : ℕ, 3 ≤ n → 1 ≤ B →
      (∀ a : α, ∀ r : ℝ, (Finset.univ.filter (fun x => x ≠ a ∧ K a x = r)).card ≤ B) →
      (∀ Y : Finset α, Y.card = n → ¬ Rainbow K Y) →
      Fintype.card α ≤ 3 + (n.choose 2).choose 2 * B)
    (hX : 3 + (n.choose 2).choose 2 *
      (d + (n*((n-1).choose 2)-1)).choose (n*((n-1).choose 2)-1) < X.card) :
    ∃ Y ⊆ X, Y.card = n ∧ Rainbow sqDistance Y := by
  classical
  by_contra h
  let K : ↥X → ↥X → ℝ := fun x y => sqDistance x.val y.val
  let t := n*((n-1).choose 2)-1
  let B := (d+t).choose t
  have hB : 1 ≤ B := Nat.choose_pos (Nat.le_add_left t d)
  have hbad : ∀ Y : Finset ↥X, Y.card = n → ¬ Rainbow K Y := by
    intro Y hYn hY
    apply h
    refine ⟨Y.image Subtype.val, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.property
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, hYn]
    · exact rainbow_image Subtype.val K sqDistance Y hY (fun _ _ _ _ h' => h')
  have hlocal : ∀ a : ↥X, ∀ r : ℝ,
      (Finset.univ.filter (fun x => x ≠ a ∧ K a x = r)).card ≤ B := by
    intro a r
    let Z := Finset.univ.filter (fun x => x ≠ a ∧ K a x = r)
    let f : ↥Z → (Fin d → ℝ) := fun x => x.val.val
    let V : ↥Z → Fin d → ℝ := fun x i => (f x - a.val) i
    have hi : Function.Injective V := by
      intro x y hxy
      have ht : f x - a.val = f y - a.val := by
        apply funext
        intro i
        exact congrFun hxy i
      exact Subtype.ext (Subtype.ext (sub_left_inj.mp ht))
    have hr : ∀ x : ↥Z, sqDistance a.val (f x) = r := by
      intro x
      exact (Finset.mem_filter.mp x.property).2.2
    have hz : ∀ Y : Finset ↥Z, Y.card = n → ¬ Rainbow (ker V) Y := by
      intro Y hYn hY
      apply hbad (Y.image Subtype.val)
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hYn]
      · exact rainbow_image Subtype.val (ker V) K Y hY (sphere_labels f a.val r hr)
    have bound : Fintype.card ↥Z ≤ B := hsphere V hi hz
    rw [Fintype.card_coe] at bound
    exact bound
  have upper := hcount K (fun x y => sqDistance_comm x.val y.val) n B hn hB (by
    intro a r
    exact filter_bound Finset.univ (fun x => x ≠ a ∧ K a x = r) B (hlocal a r)) hbad
  rw [Fintype.card_coe] at upper
  exact Nat.not_lt_of_ge upper hX

end Rainbow1088
end

/-!
# Distinct distances in high dimensions

For each fixed n ≥ 3 this bound is polynomial in the dimension d.
The threshold uses the number of monomials of degree at most
n * choose (n - 1) 2 - 1. See 'distinct_distances' below.
-/
noncomputable section
namespace Rainbow1088
open scoped Classical

variable {α : Type} [Fintype α] {d n : ℕ} {V : α → Fin d → ℝ}

theorem cost_mono (L : ℕ) {j k : ℕ} (h : j ≤ k) : cost L j ≤ cost L k :=
  Nat.add_le_add (Nat.mul_le_mul_right L h) (Nat.choose_le_choose 2 h)

theorem realize_length {t L k : ℕ} {w : α → ℝ}
    (hL : 1 ≤ L) (hb : k.choose 2 ≤ L) (hc : cost L k ≤ t)
    (hw : Low V w t) (ht : Top V w t) :
    ∃ Y : List α, Y.length = k ∧ Y.Nodup ∧ Rainbow (ker V) Y.toFinset ∧
        Top V (fun x => w x * W V L Y x) (t - cost L k) := by
  induction k with
  | zero =>
    refine ⟨[],rfl,List.nodup_nil,?_,?_⟩
    · intro a ha
      simp at ha
    · simpa [cost, W, filt] using ht
  | succ j ih =>
    have hbj := (Nat.choose_le_choose 2 (Nat.le_succ j)).trans hb
    have hcj := (cost_mono L (Nat.le_succ j)).trans hc
    obtain ⟨Y, hy, hnd, hr, hyTop⟩ := ih hbj hcj
    let r := t - cost L (j+1)
    have hs : t = cost L Y.length + (L+Y.length+r) := by
      dsimp [r]
      rw [hy, cost_succ]
      rw [cost_succ] at hc
      omega
    have hx : t - cost L j = L+Y.length+r := by
      rw [hy] at hs ⊢
      omega
    rw [hx] at hyTop
    have hby := banned_length V Y hL (by rw [hy]; exact hbj)
    have hw' : Low V w (cost L Y.length + (L+Y.length+r)) := hs ▸ hw
    obtain ⟨z,hz,hzt⟩ := advance hby hw' hyTop
    exact ⟨z :: Y, by simp [hy], List.nodup_cons.mpr ⟨fresh hz hnd,hnd⟩,
      rainbow_cons hr hz, hzt⟩

/-- The moment argument actually bounds sets with no rainbow set of inner
products, with no assumption about the individual vector lengths. -/
theorem inner_product_bound (hn : 3 ≤ n) (V : α → Fin d → ℝ)
    (hinj : Function.Injective V) (hno : ∀ Y : Finset α, Y.card = n → ¬ Rainbow (ker V) Y) :
    Fintype.card α ≤ (d + (n*((n-1).choose 2)-1)).choose (n*((n-1).choose 2)-1) := by
  let L := (n-1).choose 2
  have hL : 1 ≤ L := Nat.choose_pos (by omega : 2 ≤ n-1)
  have he : cost L (n-1) = n*L := by
    change (n-1) * L + L = n*L
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  by_contra! h
  obtain ⟨w,t,hb,hw,ht⟩ := weights V hinj (n*L-1) h
  have hcost : cost L (n-1) ≤ t := by rw [he]; omega
  obtain ⟨Y,hy,hnd,hr,hyTop⟩ := realize_length hL (le_refl ((n-1).choose 2)) hcost hw ht
  have hby := banned_length V Y hL (by rw [hy])
  have he' : cost L Y.length + (t-cost L (n-1)) = t := by rw [hy]; omega
  have hw' : Low V w (cost L Y.length + (t-cost L (n-1))) := by rw [he']; exact hw
  obtain ⟨z,hz⟩ := final_point hby hw' hyTop
  have nd : (z :: Y).Nodup := List.nodup_cons.mpr ⟨fresh hz hnd,hnd⟩
  exact hno (z :: Y).toFinset (by rw [List.toFinset_card_of_nodup nd, List.length_cons, hy]; omega)
    (rainbow_cons hr hz)

/-- The polynomial upper bound for the distinct-distance question.
Labels are squared Euclidean distances, expanded as sums of squares. -/
theorem distinct_distances (hn : 3 ≤ n) (X : Finset (Fin d → ℝ))
    (hX : 3 + (n.choose 2).choose 2 *
      (d + (n*((n-1).choose 2)-1)).choose (n*((n-1).choose 2)-1) < X.card) :
    ∃ Y ⊆ X, Y.card = n ∧ Rainbow sqDistance Y := by
  exact geometry hn X (fun V => inner_product_bound hn V)
    (fun K => counting_bound K) hX

end Rainbow1088
end

/-- Complete statement in standard coordinate notation, without local definitions. -/
theorem erdos1088_polynomial {d n : ℕ} (hn : 3 ≤ n) (X : Finset (Fin d → ℝ))
    (hX : 3 + (n.choose 2).choose 2 *
      (d + (n*((n-1).choose 2)-1)).choose (n*((n-1).choose 2)-1) < X.card) :
    ∃ Y ⊆ X, Y.card = n ∧
      ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ c ∈ Y, ∀ e ∈ Y, c ≠ e →
        (∑ i, (a i - b i)^2) = (∑ i, (c i - e i)^2) →
        (a = c ∧ b = e) ∨ (a = e ∧ b = c) :=
  Rainbow1088.distinct_distances hn X hX

#check erdos1088_polynomial
#print axioms erdos1088_polynomial

#print axioms Rainbow1088.distinct_distances
