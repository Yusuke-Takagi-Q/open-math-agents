import OMAReductions.R_oeis_a391769_R2
-- Credit: @Yusuke-Takagi-Q
-- Lean 4.33.1 port and ordinary-time modifications by Yusuke Takagi with AI assistance.
-- Based on proofs of Boleslav Bobčík and singletaps. Statement by Left to Solve contributors.
-- Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache-2.0, see LICENSE and NOTICE in lefttosolve2/open-math-agents.
-- Adapted, pruned, combined and ported to Lean 4.33.1 from
-- https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime
-- https://github.com/bbobcik/math/tree/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked
-- Boleslav Bobčík, Uniform exact-depth limits and sharp parity laws in pruned 3x+1 trees,
-- https://doi.org/10.5281/zenodo.25619200. See also https://oeis.org/A391769.
-- Modified for ordinary time, including the trial law and probability bounds.
/- MIT License for the two upstream developments
Copyright (c) 2026 singletaps
Copyright (c) 2026 Boleslav Bobčík

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
-- Ternary.Words
noncomputable section
namespace Ternary.Words
def Valid (w : List ℕ) : Prop := ∀ e ∈ w, 0 < e
def num : List ℕ → ℕ
  | [] => 0
  | a :: w => 2 ^ a * num w + 3 ^ w.length
@[simp] theorem valid_cons {a : ℕ} {w : List ℕ} :
    Valid (a :: w) ↔ 0 < a ∧ Valid w := List.forall_mem_cons
@[simp] theorem num_nil : num [] = 0 := rfl
theorem num_cons (a : ℕ) (w : List ℕ) :
    num (a :: w) = 2 ^ a * num w + 3 ^ w.length := rfl
theorem num_append (u v : List ℕ) :
    num (u ++ v) = 2 ^ u.sum * num v + 3 ^ v.length * num u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, num_cons, ih, List.length_append, List.sum_cons, pow_add]
    ring
theorem odd_num_cons {a : ℕ} (ha : 0 < a) (w : List ℕ) :
    Odd (num (a :: w)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨k, hk⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := w.length)
  refine ⟨2 ^ b * num w + k, ?_⟩
  rw [num_cons, pow_succ, hk]
  ring
private theorem exp_eq {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b := by
  have h₁ : 2 ^ a ∣ 2 ^ b * y := h ▸ dvd_mul_right _ _
  have h₂ : 2 ^ b ∣ 2 ^ a * x := h.symm ▸ dvd_mul_right _ _
  have p := ((Nat.coprime_two_left.mpr hy).pow_left a).dvd_of_dvd_mul_right h₁
  have q := ((Nat.coprime_two_left.mpr hx).pow_left b).dvd_of_dvd_mul_right h₂
  exact le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp p)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp q)
theorem num_injective {u v : List ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (he : num u = num v) :
    u = v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have huv := Nat.succ.inj hl
      rw [num_cons, num_cons, huv] at he
      have hh := Nat.add_right_cancel he
      rw [valid_cons] at hu hv
      simp only [List.sum_cons] at hs
      have hab : a = b := by
        cases u <;> cases v <;> simp only [List.length_nil, List.length_cons] at huv
        · simpa using hs
        · omega
        · omega
        · exact exp_eq (odd_num_cons (valid_cons.mp hu.2).1 _)
            (odd_num_cons (valid_cons.mp hv.2).1 _) hh
      subst b
      have huv' := ih hu.2 hv.2 huv (Nat.add_left_cancel hs)
        (Nat.mul_left_cancel (by positivity) hh)
      rw [huv']
theorem num_lt (w : List ℕ) : num w < 2 ^ w.sum * 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [num_cons, List.sum_cons, List.length_cons, pow_add, pow_succ]
    have h₁ := Nat.mul_lt_mul_of_pos_left ih (by positivity : 0 < 2 ^ a)
    have h₂ : 3 ^ w.length ≤ 2 ^ a * 2 ^ w.sum * 3 ^ w.length :=
      Nat.le_mul_of_pos_left _ (by positivity)
    linarith only [h₁, h₂, Nat.zero_le (3 ^ w.length)]
theorem num_lt_mod {w : List ℕ} {K m : ℕ} (hs : w.sum ≤ K * w.length)
    (hm : (K + 1) * w.length ≤ m) : num w < 3 ^ m := by
  apply (num_lt w).trans_le
  calc
    _ ≤ 3 ^ w.sum * 3 ^ w.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ (w.sum + w.length) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, one_mul] at hm; omega)
def residue (m : ℕ) (w : List ℕ) : ZMod (3 ^ m) :=
  (num w : ZMod (3 ^ m)) * ((↑(2 ^ w.sum : ℕ) : ZMod (3 ^ m)))⁻¹
theorem unit_two (m d : ℕ) : IsUnit (↑(2 ^ d : ℕ) : ZMod (3 ^ m)) := by
  exact ⟨ZMod.unitOfCoprime _ ((by decide : Nat.Coprime 2 3).pow d m),
    ZMod.coe_unitOfCoprime _ _⟩
theorem residue_clear (m : ℕ) (w : List ℕ) :
    residue m w * (↑(2 ^ w.sum : ℕ) : ZMod (3 ^ m)) = num w := by
  rw [residue, mul_assoc, ZMod.inv_mul_of_unit _ (unit_two _ _), mul_one]
theorem separation {u v : List ℕ} {K m : ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (hK : u.sum ≤ K * u.length)
    (hm : (K + 1) * u.length ≤ m) (hr : residue m u = residue m v) : u = v := by
  apply num_injective hu hv hl hs
  have h : (num u : ZMod (3 ^ m)) = num v := by
    rw [← residue_clear m u, ← residue_clear m v, hr, hs]
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact h.eq_of_lt_of_lt (num_lt_mod hK hm)
    (num_lt_mod (K := K) (by rw [← hs, ← hl]; exact hK) (by rw [← hl]; exact hm))
end Ternary.Words
end
-- Ternary.Paths
noncomputable section
namespace Ternary.Words
variable {w u v : List ℕ} {x t y a : ℕ}
theorem residue_iff (w : List ℕ) (m t : ℕ) :
    residue m w = (t : ZMod (3 ^ m)) ↔ 2 ^ w.sum * t ≡ num w [MOD 3 ^ m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  constructor
  · intro e
    rw [← e, mul_comm, residue_clear]
  · intro e
    apply (unit_two m w.sum).mul_right_cancel
    rw [residue_clear, ← e, mul_comm]
end Ternary.Words
end
-- Ternary.Digits
noncomputable section
namespace Ternary.Words
def low (m : ℕ) (w : List ℕ) : ℕ := (residue m w).val
def high (r m : ℕ) (w : List ℕ) : ℕ := low (r + m) w / 3 ^ r
theorem low_spec (w : List ℕ) (m : ℕ) :
    2 ^ w.sum * low m w ≡ num w [MOD 3 ^ m] :=
  (residue_iff ..).mp (ZMod.natCast_zmod_val _).symm
theorem split_low (r m : ℕ) (w : List ℕ) :
    low (r + m) w = low r w + 3 ^ r * high r m w := by
  have h := (low_spec w (r + m)).of_dvd (pow_dvd_pow 3 (Nat.le_add_right r m))
  have h' : low r w = low (r + m) w % 3 ^ r := by
    unfold low
    rw [(residue_iff ..).mpr h, ZMod.val_natCast]
    rfl
  rw [h', high, Nat.mod_add_div]
theorem low_append (u v : List ℕ) : low v.length (u ++ v) = low v.length v := by
  have h : 2 ^ (u ++ v).sum * low v.length v ≡ num (u ++ v) [MOD 3 ^ v.length] := by
    rw [List.sum_append, pow_add, mul_assoc, num_append]
    exact ((low_spec v v.length).mul_left _).trans (by simp [Nat.ModEq])
  unfold low
  rw [(residue_iff ..).mpr h, low, ZMod.natCast_zmod_val]
theorem high_congr (m : ℕ) (u v : List ℕ) :
    2 ^ v.sum * high v.length m (u ++ v) ≡
      2 ^ v.sum * high v.length m v + low m u [MOD 3 ^ m] := by
  have h₁ := low_spec (u ++ v) (v.length + m)
  have h₂ := (low_spec v (v.length + m)).mul_left (2 ^ u.sum)
  have h₃ := (low_spec u m).mul_left' (3 ^ v.length)
  rw [pow_add, num_append, List.sum_append, pow_add, mul_assoc] at h₁
  rw [pow_add] at h₂
  have h := h₁.trans (h₂.add h₃).symm
  rw [mul_left_comm (3 ^ v.length) (2 ^ u.sum), ← mul_add] at h
  replace h := h.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow v.length u.sum).mul_left
      ((by decide : Nat.Coprime 3 2).pow m u.sum))
  rw [split_low, split_low v.length m v, low_append, mul_add, mul_add,
    mul_left_comm (2 ^ v.sum) (3 ^ v.length), mul_left_comm (2 ^ v.sum) (3 ^ v.length),
    add_assoc, ← mul_add] at h
  exact (h.add_left_cancel' _).mul_left_cancel' (by positivity)
end Ternary.Words
end
-- Ternary.Shortcut
noncomputable section
namespace Ternary.Shortcut
open Words Finset
def codes : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => codes k ∪ (codes k).image (fun w => (k + 1 - w.sum) :: w)
variable {k t x y : ℕ} {w : List ℕ}
theorem mem_codes : w ∈ codes k ↔ Valid w ∧ w.sum ≤ k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [codes, Valid]
    | cons e w =>
      simp only [codes, mem_singleton, List.cons_ne_nil, valid_cons, List.sum_cons]
      simp only [false_iff]
      rintro ⟨⟨he,_⟩,hs⟩
      omega
  | succ k ih =>
    rw [codes, mem_union, ih, mem_image]
    constructor
    · rintro (⟨hw,hk⟩ | ⟨u,hu,rfl⟩)
      · exact ⟨hw,by omega⟩
      · obtain ⟨h,hk⟩ := ih.mp hu
        rw [valid_cons, List.sum_cons]
        exact ⟨⟨by omega,h⟩,by omega⟩
    · rintro ⟨hw,hk⟩
      by_cases h : w.sum ≤ k
      · exact .inl ⟨hw,h⟩
      right
      cases w with
      | nil => simp at h
      | cons e u =>
        rw [valid_cons] at hw
        rw [List.sum_cons] at hk h
        exact ⟨u,ih.mpr ⟨hw.2,by omega⟩,by rw [show k + 1 - u.sum = e by omega]⟩
end Ternary.Shortcut
end
-- Ternary.Enumeration
noncomputable section
namespace Ternary.Shortcut
open Words Finset
variable {k t x : ℕ} {w : List ℕ}
variable {R : Type*} [CommSemiring R]
theorem length_le {w : List ℕ} (hw : Valid w) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [valid_cons] at hw
    specialize ih hw.2
    rw [List.length_cons, List.sum_cons]
    omega
end Ternary.Shortcut
end
-- Ternary.IntegerTree
noncomputable section
namespace Ternary.IntegerTree
open Finset
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3*x+1)/2
theorem one_bound (x : ℤ) : |x| ≤ 2 * |T x| := by
  apply abs_le.mpr
  have hp := le_abs_self (T x)
  have hn := neg_le_abs (T x)
  unfold T at *
  split <;> split at hp <;> split at hn <;> omega
theorem bound (k : ℕ) (x : ℤ) : |x| ≤ 2^k * |T^[k] x| := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ',mul_assoc]
    exact (one_bound x).trans (mul_le_mul_of_nonneg_left (ih _) (by decide))
def pre (k : ℕ) (t : ℤ) : Finset ℤ :=
  (Icc (-(2^k * |t|)) (2^k * |t|)).filter (fun x => T^[k] x = t)
def pruned (k : ℕ) (t : ℤ) : Finset ℤ := (pre k t).filter fun x => ¬3 ∣ x
variable {k : ℕ} {x t : ℤ}
theorem mem_pre : x ∈ pre k t ↔ T^[k] x = t := by
  rw [pre,mem_filter,mem_Icc,← abs_le]
  exact and_iff_right_of_imp fun h => h ▸ bound k x
theorem mem_pruned : x ∈ pruned k t ↔ T^[k] x = t ∧ ¬3 ∣ x := by
  rw [pruned,mem_filter,mem_pre]
end Ternary.IntegerTree
end
-- Ternary.Information
noncomputable section
namespace Ternary
open Finset Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
structure Law (a : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1
def Dominated (a b : ι → ℝ) : Prop := ∀ i, 0 < a i → 0 < b i
def ent (a : ι → ℝ) : ℝ := -(∑ i, a i * log (a i))
def kl (a b : ι → ℝ) : ℝ := ∑ i, a i * (log (a i) - log (b i))
def left (Q : ι × κ → ℝ) (x : ι) : ℝ := ∑ y, Q (x, y)
def right (Q : ι × κ → ℝ) (y : κ) : ℝ := ∑ x, Q (x, y)
def independent (a : ι → ℝ) (b : κ → ℝ) (z : ι × κ) : ℝ := a z.1 * b z.2
def mi (Q : ι × κ → ℝ) : ℝ := kl Q (independent (left Q) (right Q))
variable {a b : ι → ℝ} {d : κ → ℝ} {Q : ι × κ → ℝ}
theorem Law.exists_pos (ha : Law a) : ∃ i, 0 < a i := by
  obtain ⟨i, _, h⟩ := exists_ne_zero_of_sum_ne_zero (ha.total ▸ one_ne_zero : ∑ i, a i ≠ 0)
  exact ⟨i, lt_of_le_of_ne (ha.nonneg i) (Ne.symm h)⟩
theorem Law.le_one (ha : Law a) (i : ι) : a i ≤ 1 := by
  rw [← ha.total]
  exact single_le_sum (fun j _ => ha.nonneg j) (mem_univ i)
theorem Law.left (hQ : Law Q) : Law (Ternary.left Q) where
  nonneg x := sum_nonneg fun y _ => hQ.nonneg (x, y)
  total := (Fintype.sum_prod_type Q).symm.trans hQ.total
theorem Law.right (hQ : Law Q) : Law (Ternary.right Q) where
  nonneg y := sum_nonneg fun x _ => hQ.nonneg (x, y)
  total := by
    unfold Ternary.right
    rw [sum_comm]
    exact hQ.left.total
theorem Law.independent (ha : Law a) (hd : Law d) : Law (Ternary.independent a d) where
  nonneg z := mul_nonneg (ha.nonneg z.1) (hd.nonneg z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Ternary.independent, ← mul_sum, hd.total, mul_one, ha.total]
theorem left_pos (hQ : Law Q) {x : ι} {y : κ} (h : 0 < Q (x, y)) :
    0 < left Q x :=
  h.trans_le (single_le_sum (f := fun j => Q (x, j)) (fun _ _ => hQ.nonneg _) (mem_univ y))
theorem right_pos (hQ : Law Q) {x : ι} {y : κ} (h : 0 < Q (x, y)) :
    0 < right Q y :=
  h.trans_le (single_le_sum (f := fun i => Q (i, y)) (fun _ _ => hQ.nonneg _) (mem_univ x))
theorem joint_dominated (hQ : Law Q) : Dominated Q (independent (left Q) (right Q)) := by
  rintro ⟨x,y⟩ h
  exact mul_pos (left_pos hQ h) (right_pos hQ h)
theorem sum_left (Q : ι × κ → ℝ) (g : ι → ℝ) :
    ∑ z, Q z * g z.1 = ∑ x, left Q x * g x := by
  rw [Fintype.sum_prod_type]
  simp only [left, sum_mul]
theorem sum_right (Q : ι × κ → ℝ) (g : κ → ℝ) :
    ∑ z, Q z * g z.2 = ∑ y, right Q y * g y := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [right, sum_mul]
private theorem kl_gap_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (hne : x ≠ y) : 0 < x * (log x - log y) - (x - y) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simpa using lt_of_le_of_ne hy hne
  have h := Real.log_lt_sub_one_of_pos (div_pos (hs hx) hx)
    (mt (div_eq_one_iff_eq hx.ne').mp hne.symm)
  rw [Real.log_div (hs hx).ne' hx.ne'] at h
  have hh := mul_lt_mul_of_pos_left h hx
  rw [mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at hh
  linarith only [hh]
theorem kl_bounds (ha : Law a) (hb : Law b) (hs : Dominated a b) :
    0 ≤ kl a b ∧ (kl a b = 0 ↔ a = b) := by
  let g (i : ι) := a i * (log (a i) - log (b i)) - (a i - b i)
  have gp : ∀ i, a i ≠ b i → 0 < g i :=
    fun i h => kl_gap_pos (ha.nonneg i) (hb.nonneg i) (hs i) h
  have gn : ∀ i ∈ univ, 0 ≤ g i := by
    intro i _
    by_cases h : a i = b i
    · simp [g, h]
    exact (gp i h).le
  have eq : kl a b = ∑ i, g i := by
    simp only [g, sum_sub_distrib, ha.total, hb.total, sub_self, sub_zero, kl]
  refine ⟨eq.symm ▸ sum_nonneg gn, ?_, ?_⟩
  · rw [eq, sum_eq_zero_iff_of_nonneg gn]
    intro h
    funext i
    by_contra hn
    exact (gp i hn).ne' (h i (mem_univ i))
  · rintro rfl
    simp [kl]
theorem mi_nonneg (hQ : Law Q) : 0 ≤ mi Q :=
  (kl_bounds hQ (hQ.left.independent hQ.right) (joint_dominated hQ)).1
theorem mi_zero_iff (hQ : Law Q) :
    mi Q = 0 ↔ Q = independent (left Q) (right Q) :=
  (kl_bounds hQ (hQ.left.independent hQ.right) (joint_dominated hQ)).2
theorem mi_ent (hQ : Law Q) : mi Q = ent (left Q) + ent (right Q) - ent Q := by
  have decomp : mi Q = ∑ z, (Q z * log (Q z) - Q z * log (left Q z.1)
      - Q z * log (right Q z.2)) := by
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    rcases (hQ.nonneg (x,y)).eq_or_lt with h | h
    · simp [← h]
    simp only [independent, Real.log_mul (left_pos hQ h).ne' (right_pos hQ h).ne']
    ring
  rw [decomp, sum_sub_distrib, sum_sub_distrib, sum_left Q (fun x => log (left Q x)),
      sum_right Q (fun y => log (right Q y))]
  unfold ent
  ring
end Ternary
end
-- Ternary.Gibbs
noncomputable section
namespace Ternary
open Finset Real
variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {q : ℝ}
private theorem sum_div_const (c : ℝ) (f : ι → ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
def moment (q : ℝ) (a : ι → ℝ) : ℝ := ∑ i, a i ^ q
def tilt (q : ℝ) (a : ι → ℝ) (i : ι) : ℝ := a i ^ q / moment q a
theorem moment_pos (ha : Law a) (q : ℝ) : 0 < moment q a := by
  obtain ⟨i,hi⟩ := ha.exists_pos
  exact sum_pos' (fun j _ => rpow_nonneg (ha.nonneg j) _)
    ⟨i,mem_univ _, rpow_pos_of_pos hi _⟩
theorem Law.tilt (ha : Law a) (q : ℝ) : Law (Ternary.tilt q a) where
  nonneg i := div_nonneg (rpow_nonneg (ha.nonneg i) _) (moment_pos ha q).le
  total := by
    simp only [Ternary.tilt, ← sum_div_const]
    exact div_self (moment_pos ha q).ne'
theorem tilt_pos (ha : Law a) (q : ℝ) {i : ι} (hi : 0 < a i) :
    0 < tilt q a i := div_pos (rpow_pos_of_pos hi _) (moment_pos ha q)
theorem log_tilt (ha : Law a) (q : ℝ) {i : ι} (hi : 0 < a i) :
    log (tilt q a i) = q * log (a i) - log (moment q a) := by
  rw [tilt, Real.log_div (rpow_pos_of_pos hi q).ne' (moment_pos ha q).ne',
      Real.log_rpow hi]
theorem score_identity (ha : Law a) (hb : Law b) (hs : Dominated b a) (q : ℝ) :
    ent b + q * (∑ i, b i * log (a i)) = log (moment q a) - kl b (tilt q a) := by
  have key : kl b (tilt q a) =
      ∑ i, (b i * log (b i) - q * (b i * log (a i)) + b i * log (moment q a)) := by
    apply sum_congr rfl
    intro i _
    rcases (hb.nonneg i).eq_or_lt with h | h
    · simp [← h]
    rw [log_tilt ha q (hs i h)]
    ring
  rw [key, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_mul, hb.total, one_mul, ent]
  ring
theorem score_le (ha : Law a) (hb : Law b) (hs : Dominated b a) (q : ℝ) :
    ent b + q * (∑ i, b i * log (a i)) ≤ log (moment q a) := by
  rw [score_identity ha hb hs]
  exact sub_le_self _ (kl_bounds hb (ha.tilt q) (fun i h => tilt_pos ha q (hs i h))).1
theorem score_le_ent (ha : Law a) (hb : Law b) (hs : Dominated b a) (hq : 0 ≤ q) :
    ent b + q * (∑ i, b i * log (a i)) ≤ -(q - 1) * ent b := by
  have hh := (kl_bounds hb ha hs).1
  simp only [kl, mul_sub, sum_sub_distrib] at hh
  unfold ent
  linarith only [mul_nonneg hq hh]
variable {G : Type*} [Fintype G] [AddCommGroup G]
def shear (Q : G × G → ℝ) (z : G × G) : ℝ := Q (z.1 - z.2, z.2)
def convolve (a b : G → ℝ) : G → ℝ := left (shear (independent a b))
theorem shear_sum (Q : G × G → ℝ) (f : G × G → ℝ) :
    ∑ z, shear Q z * f z = ∑ z : G × G, Q z * f (z.1 + z.2, z.2) := by
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  exact Fintype.sum_equiv e _ _ (by intro p; simp [e, shear])
theorem shear_right (Q : G × G → ℝ) : right (shear Q) = right Q := by
  funext y
  simpa [right, shear, sub_eq_add_neg] using
    (Equiv.sum_comp (Equiv.addRight (-y)) (fun x => Q (x,y)))
theorem shear_total (Q : G × G → ℝ) : ∑ z, shear Q z = ∑ z, Q z := by
  simpa using shear_sum Q (fun _ => 1)
theorem Law.shear {Q : G × G → ℝ} (hQ : Law Q) : Law (Ternary.shear Q) where
  nonneg _ := hQ.nonneg _
  total := (shear_total Q).trans hQ.total
theorem Law.convolve {a b : G → ℝ} (ha : Law a) (hb : Law b) :
    Law (Ternary.convolve a b) := (ha.independent hb).shear.left
def gibbs (q : ℝ) (a b : G → ℝ) (v : G × G) : ℝ :=
  a v.1 * b v.2 * convolve a b (v.1 + v.2) ^ (q - 1) / moment q (convolve a b)
section
variable {a b : G → ℝ}
theorem gibbs_sum (ha : Law a) (hb : Law b) (hq : 1 < q) :
    left (shear (gibbs q a b)) = tilt q (convolve a b) := by
  funext z
  let c := convolve a b
  have hc := ha.convolve hb
  have hz : c z * c z ^ (q - 1) = c z ^ q := by
    rcases (hc.nonneg z).eq_or_lt with h | h
    · change 0 = c z at h
      rw [← h, zero_mul, Real.zero_rpow (by linarith : q ≠ 0)]
    · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
  simp only [left, shear, gibbs, tilt, sub_add_cancel, ← sum_div_const, ← sum_mul]
  exact congrArg (fun x => x / moment q c) hz
theorem gibbs_law (ha : Law a) (hb : Law b) (hq : 1 < q) :
    Law (gibbs q a b) where
  nonneg v := div_nonneg
    (mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _))
      (rpow_nonneg ((ha.convolve hb).nonneg _) _)) (moment_pos (ha.convolve hb) q).le
  total := by
    rw [← shear_total, Fintype.sum_prod_type]
    change ∑ z, left (shear (gibbs q a b)) z = 1
    rw [gibbs_sum ha hb hq]
    exact ((ha.convolve hb).tilt q).total
private theorem gibbs_inputs (ha : Law a) (hb : Law b) (hq : 1 < q)
    (x y : G) (h : 0 < gibbs q a b (x,y)) :
    0 < a x ∧ 0 < b y ∧ 0 < convolve a b (x+y) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases (ha.nonneg x).eq_or_lt with z | z
    · simp [gibbs, ← z] at h
    exact z
  · rcases (hb.nonneg y).eq_or_lt with z | z
    · simp [gibbs, ← z] at h
    exact z
  · rcases ((ha.convolve hb).nonneg (x+y)).eq_or_lt with z | z
    · simp [gibbs, ← z, Real.zero_rpow (sub_pos.mpr hq).ne'] at h
    exact z
theorem gibbs_support (ha : Law a) (hb : Law b) (_hq : 1 < q) :
    Dominated (left (gibbs q a b)) (tilt q a) ∧ Dominated (right (gibbs q a b)) b := by
  constructor
  · intro x hx
    apply tilt_pos ha
    rcases (ha.nonneg x).eq_or_lt with ha' | ha'
    · simp [left, gibbs, ← ha'] at hx
    exact ha'
  · intro y hy
    rcases (hb.nonneg y).eq_or_lt with hb' | hb'
    · simp [right, gibbs, ← hb'] at hy
    exact hb'
end
section
variable {a b : G → ℝ}
private theorem gibbs_log_point (ha : Law a) (hb : Law b) (hq : 1 < q)
    (x y : G) (h : 0 < gibbs q a b (x,y)) :
    log (moment q a / moment q (convolve a b)) =
    (log (left (gibbs q a b) x) - log (tilt q a x)) +
    q * (log (right (gibbs q a b) y) - log (b y)) +
    (log (gibbs q a b (x,y)) -
      log (independent (left (gibbs q a b)) (right (gibbs q a b)) (x,y))) +
    (q-1) * (log (shear (gibbs q a b) (x+y,y)) -
      log (independent (left (shear (gibbs q a b))) (right (shear (gibbs q a b))) (x+y,y))) := by
  obtain ⟨hx,hy,hc⟩ := gibbs_inputs ha hb hq x y h
  have hQ := gibbs_law ha hb hq
  have hL := left_pos hQ h
  have hR := right_pos hQ h
  have hS := tilt_pos (ha.convolve hb) q hc
  have hW : log (gibbs q a b (x,y)) =
      log (a x) + log (b y) + (q-1) * log (convolve a b (x+y))
        - log (moment q (convolve a b)) := by
    change log (a x * b y * convolve a b (x+y) ^ (q-1) / moment q (convolve a b)) = _
    rw [Real.log_div (mul_pos (mul_pos hx hy) (rpow_pos_of_pos hc _)).ne'
      (moment_pos (ha.convolve hb) _).ne',
      Real.log_mul (mul_pos hx hy).ne' (rpow_pos_of_pos hc _).ne',
      Real.log_mul hx.ne' hy.ne', Real.log_rpow hc]
  rw [gibbs_sum ha hb hq, shear_right]
  simp only [independent, Real.log_mul hL.ne' hR.ne', Real.log_mul hS.ne' hR.ne',
    Real.log_div (moment_pos ha q).ne' (moment_pos (ha.convolve hb) q).ne',
    log_tilt ha q hx, log_tilt (ha.convolve hb) q hc, shear, add_sub_cancel_right, hW]
  ring
theorem gibbs_identity (ha : Law a) (hb : Law b) (hq : 1 < q) :
    log (moment q a / moment q (convolve a b)) =
      kl (left (gibbs q a b)) (tilt q a) + q * kl (right (gibbs q a b)) b +
      mi (gibbs q a b) + (q-1) * mi (shear (gibbs q a b)) := by
  let J := gibbs q a b
  let L x := log (left J x) - log (tilt q a x)
  let R y := log (right J y) - log (b y)
  let I (P : G × G → ℝ) (z : G × G) :=
    log (P z) - log (independent (left P) (right P) z)
  let c := log (moment q a / moment q (convolve a b))
  have hJ : Law J := gibbs_law ha hb hq
  have hpt (z : G × G) :
      J z * c = J z * L z.1 + q * (J z * R z.2) + J z * I J z +
        (q-1) * (J z * I (shear J) (z.1+z.2,z.2)) := by
    rcases (hJ.nonneg z).eq_or_lt with hz | hz
    · simp only [← hz, zero_mul, mul_zero, zero_add]
    obtain ⟨x,y⟩ := z
    have hh : c = L x + q * R y + I J (x,y) + (q-1) * I (shear J) (x+y,y) :=
      gibbs_log_point ha hb hq x y hz
    rw [hh]
    dsimp only
    ring
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun z _ => hpt z)
  rw [← sum_mul, hJ.total, one_mul, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, sum_left J L, sum_right J R,
    ← shear_sum J (I (shear J))] at hsum
  exact hsum
theorem gibbs_nonneg (ha : Law a) (hb : Law b) (hq : 1 < q) :
    0 ≤ log (moment q a / moment q (convolve a b)) := by
  have hJ := gibbs_law ha hb hq
  obtain ⟨hl,hr⟩ := gibbs_support ha hb hq
  rw [gibbs_identity ha hb hq]
  exact add_nonneg (add_nonneg (add_nonneg (kl_bounds hJ.left (ha.tilt q) hl).1
    (mul_nonneg (by linarith) (kl_bounds hJ.right hb hr).1)) (mi_nonneg hJ))
    (mul_nonneg (by linarith) (mi_nonneg hJ.shear))
end
end Ternary
end
-- Ternary.Rigidity
noncomputable section
namespace Ternary
open Finset Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def push [DecidableEq κ] (f : ι → κ) (a : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, if f i = j then a i else 0
theorem Law.push [DecidableEq κ] {a : ι → ℝ} (ha : Law a) (f : ι → κ) :
    Law (Ternary.push f a) where
  nonneg j := by
    apply sum_nonneg
    intro i _
    split
    · exact ha.nonneg i
    · exact le_rfl
  total := by
    unfold Ternary.push
    rw [sum_comm]
    simpa using ha.total
theorem exists_distinct_of_ent_pos [DecidableEq κ] {a : ι → ℝ} (ha : Law a)
    {f : ι → κ} (h : 0 < ent (push f a)) :
    ∃ u v, 0 < a u ∧ 0 < a v ∧ f u ≠ f v := by
  obtain ⟨u,hu⟩ := ha.exists_pos
  by_contra hn
  have eq (j : κ) : push f a j = if f u = j then 1 else 0 := by
    calc
      push f a j = ∑ i, if f u = j then a i else 0 := by
        apply sum_congr rfl
        intro i _
        rcases (ha.nonneg i).eq_or_lt with hi | hi
        · simp [← hi]
        have hv : f u = f i := by
          by_contra he
          exact hn ⟨u, i, hu, hi, he⟩
        rw [hv]
      _ = _ := by by_cases hj : f u = j <;> simp [hj, ha.total]
  have hz : ent (push f a) = 0 := by
    unfold ent
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro j _
    rw [eq]
    split <;> simp
  exact h.ne' hz
variable {G : Type*} [Fintype G] [AddCommGroup G]
theorem mi_rigid_translation {Q : G × G → ℝ} (hQ : Law Q)
    (hzero : mi Q + mi (shear Q) = 0)
    {u v : G} (hu : 0 < right Q u) (hv : 0 < right Q v) (x : G) :
    left Q (x + (u-v)) = left Q x := by
  have h1 := (mi_zero_iff hQ).mp (by linarith [mi_nonneg hQ, mi_nonneg hQ.shear])
  have h2 := (mi_zero_iff hQ.shear).mp (by linarith [mi_nonneg hQ, mi_nonneg hQ.shear])
  have he (w : G) (hw : 0 < right Q w) (a : G) :
      left Q a = left (shear Q) (a+w) := by
    apply mul_right_cancel₀ hw.ne'
    calc
      _ = Q (a,w) := (congrFun h1 (a,w)).symm
      _ = shear Q (a+w,w) := by simp [shear]
      _ = _ := by
        have H := congrFun h2 (a+w,w)
        rw [shear_right] at H
        exact H
  rw [he v hv, he u hu]
  simp [add_assoc]
def lowDigit {p D : ℕ} (hD : 0 < D) (x : ZMod (p^D)) : ZMod p :=
  ZMod.castHom (dvd_pow_self p hD.ne') (ZMod p) x
theorem unit_difference {p D : ℕ} [Fact p.Prime] (hD : 0 < D) {u v : ZMod (p^D)}
    (h : lowDigit hD u ≠ lowDigit hD v) : IsUnit (u-v) := by
  let t := u-v
  have ht : lowDigit hD t ≠ 0 := by
    unfold lowDigit t
    rw [map_sub]
    exact sub_ne_zero.mpr h
  have hc : (t.val : ZMod p) ≠ 0 := by
    have he : lowDigit hD t = (t.val : ZMod p) := by
      unfold lowDigit
      have he := congrArg (ZMod.castHom (dvd_pow_self p hD.ne') (ZMod p))
        (ZMod.natCast_zmod_val t)
      rw [map_natCast] at he
      exact he.symm
    exact he ▸ ht
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (p:=p) (a:=t.val) Fact.out hD).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr hc)
  rw [ZMod.natCast_zmod_val] at hu
  exact hu
theorem constant_of_unit_period {m : ℕ} [NeZero m] (f : ZMod m → ℝ)
    {a : ZMod m} (ha : IsUnit a) (h : ∀ x, f (x+a) = f x) (z : ZMod m) :
    f z = f 0 := by
  have hn (n : ℕ) : f (n • a) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, h, ih]
  have hz := hn (z * a⁻¹).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, mul_comm a⁻¹ a,
    ZMod.mul_inv_of_unit a ha, mul_one] at hz
  exact hz
theorem ent_constant {a : ι → ℝ} (ha : Law a) {c : ℝ} (hc : ∀ x, a x = c) :
    ent a = Real.log (Fintype.card ι) := by
  have hm : (Fintype.card ι : ℝ) * c = 1 := by
    simpa only [hc, sum_const, card_univ, nsmul_eq_mul] using ha.total
  have he : ∑ i, a i * log (a i) = (∑ i, a i) * log c := by
    rw [sum_mul]
    exact sum_congr rfl (by intro i _; rw [hc i])
  rw [ent, he, ha.total, one_mul]
  have hi : c = (Fintype.card ι : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hm
  rw [hi, log_inv, neg_neg]
theorem exact_rigidity {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {Q : ZMod (p^D) × ZMod (p^D) → ℝ} (hQ : Law Q)
    (h : 0 < ent (push (lowDigit hD) (right Q)))
    (hzero : mi Q + mi (shear Q) = 0) :
    (∀ x, left Q x = left Q 0) ∧ ent (left Q) = (D : ℝ) * log p := by
  obtain ⟨u,v,hu,hv,hd⟩ := exists_distinct_of_ent_pos hQ.right h
  have hm := constant_of_unit_period (left Q) (unit_difference hD hd)
    (mi_rigid_translation hQ hzero hu hv)
  refine ⟨hm, ?_⟩
  rw [ent_constant hQ.left hm, ZMod.card, Nat.cast_pow, Real.log_pow]
theorem law_compact (α : Type*) [Fintype α] : IsCompact {a : α → ℝ | Law a} := by
  have hc : IsClosed {a : α → ℝ | Law a} := by
    have he : {a : α → ℝ | Law a} =
        {a | ∀ i, 0 ≤ a i} ∩ {a | ∑ i, a i = 1} := by
      ext x
      exact ⟨fun h => ⟨h.nonneg, h.total⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [he, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : α → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro a ha
  exact ⟨fun i => ha.nonneg i, fun i => ha.le_one i⟩
theorem continuous_ent : Continuous (ent (ι := ι)) :=
  (continuous_finsetSum _ fun i _ => continuous_mul_log.comp (continuous_apply i)).neg
omit [Fintype ι] in
theorem continuous_left : Continuous (left (ι := ι) (κ := κ)) :=
  continuous_pi fun x => continuous_finsetSum _ fun y _ => continuous_apply (x, y)
omit [Fintype κ] in
theorem continuous_right : Continuous (right (ι := ι) (κ := κ)) :=
  continuous_pi fun y => continuous_finsetSum _ fun x _ => continuous_apply (x, y)
omit [Fintype κ] in
theorem continuous_push [DecidableEq κ] (f : ι → κ) : Continuous (push f) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  by_cases hj : f i = j
  · simp only [hj, ite_true]
    exact continuous_apply i
  · simp only [hj, ite_false]
    exact continuous_const
omit [Fintype G] in
theorem continuous_shear : Continuous (shear (G := G)) :=
  continuous_pi fun z => continuous_apply (z.1 - z.2, z.2)
def miExt (Q : ι × κ → ℝ) : ℝ := ent (left Q) + ent (right Q) - ent Q
theorem continuous_miExt : Continuous (miExt (ι := ι) (κ := κ)) :=
  ((continuous_ent.comp continuous_left).add (continuous_ent.comp continuous_right)).sub
    continuous_ent
theorem log_prime_pos (p : ℕ) [hp : Fact p.Prime] : 0 < log p := by
  apply Real.log_pos
  exact_mod_cast hp.out.one_lt
theorem block_rigidity {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ k : ℝ, 0 < k ∧ ∀ Q : ZMod (p^D) × ZMod (p^D) → ℝ, Law Q →
      δ * log p ≤ ent (push (lowDigit hD) (right Q)) →
      mi Q + mi (shear Q) ≤ k → (1-ξ) * D * log p ≤ ent (left Q) := by
  let R := ZMod (p^D)
  let bad : Set (R × R → ℝ) :=
    ({Q | Law Q} ∩ {Q | δ * log p ≤ ent (push (lowDigit hD) (right Q))}) ∩
    {Q | ent (left Q) ≤ (1-ξ) * D * log p}
  have hc : IsCompact bad := by
    refine ((law_compact _).inter_right ?_).inter_right ?_
    · exact isClosed_le continuous_const
        (continuous_ent.comp ((continuous_push _).comp continuous_right))
    · exact isClosed_le (continuous_ent.comp continuous_left) continuous_const
  by_cases hb : bad.Nonempty
  · let F := fun Q : R × R → ℝ => miExt Q + miExt (shear Q)
    have hf : Continuous F := continuous_miExt.add (continuous_miExt.comp continuous_shear)
    have he (Q : R × R → ℝ) (h : Law Q) : F Q = mi Q + mi (shear Q) := by
      rw [mi_ent h, mi_ent h.shear]
      rfl
    obtain ⟨Q, hQ, hmin⟩ := hc.exists_isMinOn hb hf.continuousOn
    have h : Law Q := hQ.1.1
    have hp := log_prime_pos p
    have hpos : 0 < F Q := by
      rw [he Q h]
      refine lt_of_le_of_ne (add_nonneg (mi_nonneg h) (mi_nonneg h.shear)) ?_
      intro hz
      have hm := (exact_rigidity hD h ((mul_pos hδ hp).trans_le hQ.1.2) hz.symm).2
      have hlt := mul_pos (mul_pos hξ (Nat.cast_pos.mpr hD : 0 < (D : ℝ))) hp
      linarith [show ent (left Q) ≤ (1-ξ) * D * log p from hQ.2]
    refine ⟨F Q / 2, half_pos hpos, ?_⟩
    intro P hP heP hs
    by_contra! hlt
    have hi := isMinOn_iff.mp hmin P ⟨⟨hP, heP⟩, hlt.le⟩
    rw [he P hP] at hi
    exact (not_le_of_gt (half_lt_self hpos)) (hi.trans hs)
  · refine ⟨1, one_pos, ?_⟩
    intro P hP heP _
    by_contra! hlt
    exact hb ⟨P, ⟨hP, heP⟩, hlt.le⟩
end Ternary
end
-- Ternary.Estimates
noncomputable section
namespace Ternary
open Finset Real
variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}
theorem ent_nonneg (ha : Law a) : 0 ≤ ent a := by
  exact neg_nonneg.mpr (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (ha.nonneg i)
      (Real.log_nonpos (ha.nonneg i) (ha.le_one i)))
theorem ent_le_card (ha : Law a) : ent a ≤ log (Fintype.card ι) := by
  obtain ⟨i, _⟩ := ha.exists_pos
  let _ : Nonempty ι := ⟨i⟩
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hu : Law u := by
    refine ⟨fun _ => (inv_pos.mpr hc).le, ?_⟩
    simp only [u, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h := (kl_bounds ha hu (fun _ _ => inv_pos.mpr hc)).1
  simp only [kl, u, log_inv, sub_neg_eq_add, mul_add, sum_add_distrib, ← sum_mul,
    ha.total, one_mul] at h
  unfold ent
  linarith
theorem cross_ent_lower (ha : Law a) (hs : Dominated a b) {t : ℝ}
    (hb : ∀ i, b i ≤ exp (-t)) : t ≤ ent a + kl a b := by
  have hs' : ∑ i, a i * log (b i) ≤ ∑ i, a i * (-t) := by
    apply sum_le_sum
    intro i _
    rcases (ha.nonneg i).eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hs i h)).mpr (hb i)) h.le
  rw [← sum_mul, ha.total, one_mul] at hs'
  simp only [ent, kl, mul_sub, sum_sub_distrib]
  linarith
section
variable {G : Type*} [Fintype G] [AddCommGroup G] {a b : G → ℝ} {q t : ℝ}
theorem gibbs_estimates (ha : Law a) (hb : Law b) (hq : 1 < q)
    (ht : ∀ y, b y ≤ exp (-t)) :
    let Q := gibbs q a b
    let L := log (moment q a / moment q (convolve a b))
    mi Q + mi (shear Q) ≤ L + L / (q-1) ∧
    kl (left Q) (tilt q a) + kl (right Q) b ≤ L ∧
    t - L ≤ ent Q - ent (left Q) := by
  let Q := gibbs q a b
  let L := log (moment q a / moment q (convolve a b))
  have hQ : Law Q := gibbs_law ha hb hq
  obtain ⟨hl, hr⟩ := gibbs_support ha hb hq
  have hx : 0 ≤ kl (left Q) (tilt q a) := (kl_bounds hQ.left (ha.tilt q) hl).1
  have hy : 0 ≤ kl (right Q) b := (kl_bounds hQ.right hb hr).1
  have he : L = kl (left Q) (tilt q a) + q * kl (right Q) b +
      mi Q + (q-1) * mi (shear Q) := gibbs_identity ha hb hq
  have hm := mi_nonneg hQ
  have ht' := mul_nonneg (sub_pos.mpr hq).le (mi_nonneg hQ.shear)
  have hy' := mul_nonneg (sub_pos.mpr hq).le hy
  have hu : mi Q ≤ L := by linarith only [he, hx, hy, ht', hy']
  have hv : mi (shear Q) ≤ L / (q-1) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    linarith only [he, hx, hy, hm, hy']
  refine ⟨add_le_add hu hv, ?_, ?_⟩
  · change kl (left Q) (tilt q a) + kl (right Q) b ≤ L
    linarith only [he, hm, ht', hy']
  · change t - L ≤ ent Q - ent (left Q)
    linarith only [he, hx, ht', hy', mi_ent hQ, cross_ent_lower hQ.right hr ht]
end
section
variable {p D : ℕ} [Fact p.Prime] {ω ξ : ℝ}
end
section
variable {p D : ℕ} [Fact p.Prime] {ω ξ q σ Δ : ℝ}
end
end Ternary
end
-- Ternary.Conditioning
noncomputable section
namespace Ternary
open Finset Real
variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] {Q : Ω → ℝ}
def pair (X : Ω → α) (Y : Ω → β) (v : Ω) : α × β := (X v, Y v)
def SameInfo (A : Ω → α) (B : Ω → β) : Prop := ∀ u v, A u = A v ↔ B u = B v
def H (Q : Ω → ℝ) (X : Ω → α) : ℝ := ent (push X Q)
def cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (p : α) (x : β) : ℝ :=
  push (pair P X) Q (p,x) / push P Q p
def condH (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) : ℝ :=
  ∑ p, push P Q p * ent (cond Q P X p)
theorem push_sum (X : Ω → α) (Q : Ω → ℝ) (g : α → ℝ) :
    ∑ x, push X Q x * g x = ∑ v, Q v * g (X v) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]
omit [Fintype α] in
theorem push_pos (hQ : Law Q) (X : Ω → α) {v : Ω} (hv : 0 < Q v) :
    0 < push X Q (X v) := by
  apply sum_pos'
  · intro i _
    split
    · exact hQ.nonneg _
    · exact le_rfl
  · exact ⟨v, mem_univ _, by simp [hv]⟩
theorem H_eq (X : Ω → α) (Q : Ω → ℝ) :
    H Q X = -(∑ v, Q v * log (push X Q (X v))) := by
  rw [H, ent, push_sum X Q (fun x => log (push X Q x))]
omit [Fintype α] [Fintype β] in
theorem SameInfo.mass {X : Ω → α} {Y : Ω → β} (h : SameInfo X Y) (Q : Ω → ℝ) (v : Ω) :
    push X Q (X v) = push Y Q (Y v) := by
  apply sum_congr rfl
  intro w _
  simp only [h w v]
theorem SameInfo.H_eq {X : Ω → α} {Y : Ω → β} (h : SameInfo X Y) (Q : Ω → ℝ) :
    H Q X = H Q Y := by
  rw [Ternary.H_eq, Ternary.H_eq]
  simp only [h.mass Q]
omit [Fintype α] in
theorem left_push (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    left (push (pair X Y) Q) = push X Q := by
  funext x
  unfold left push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : X v = x <;> simp [pair, h]
omit [Fintype β] in
theorem right_push (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    right (push (pair X Y) Q) = push Y Q := by
  funext y
  unfold right push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : Y v = y <;> simp [pair, h]
theorem mi_push (hQ : Law Q) (X : Ω → α) (Y : Ω → β) :
    mi (push (pair X Y) Q) = H Q X + H Q Y - H Q (pair X Y) := by
  rw [mi_ent (hQ.push _), left_push, right_push]
  rfl
theorem Law.cond (hQ : Law Q) (P : Ω → α) (X : Ω → β) {p : α}
    (hp : 0 < Ternary.push P Q p) : Law (Ternary.cond Q P X p) where
  nonneg x := div_nonneg ((hQ.push _).nonneg _) hp.le
  total := by
    simp only [Ternary.cond, div_eq_mul_inv, ← sum_mul]
    change Ternary.left (Ternary.push (pair P X) Q) p * _ = _
    rw [left_push, mul_inv_cancel₀ hp.ne']
omit [Fintype α] [Fintype β] in
theorem cond_pos (hQ : Law Q) (P : Ω → α) (X : Ω → β) {v : Ω} (hv : 0 < Q v) :
    0 < cond Q P X (P v) (X v) :=
  div_pos (push_pos hQ (pair P X) hv) (push_pos hQ P hv)
theorem cond_mul (hQ : Law Q) (P : Ω → α) (X : Ω → β) (p : α) (x : β) :
    push P Q p * cond Q P X p x = push (pair P X) Q (p,x) := by
  rcases ((hQ.push P).nonneg p).eq_or_lt with h | h
  · have hz : push (pair P X) Q (p,x) = 0 := by
      apply le_antisymm _ ((hQ.push _).nonneg _)
      by_contra! ht
      have hl := left_pos (hQ.push (pair P X)) ht
      rw [left_push] at hl
      exact hl.ne h
    rw [← h, zero_mul, hz]
  · exact mul_div_cancel₀ _ h.ne'
theorem cond_sum (hQ : Law Q) (P : Ω → α) (X : Ω → β) (g : α → β → ℝ) :
    (∑ p, push P Q p * ∑ x, cond Q P X p x * g p x) =
    ∑ v, Q v * g (P v) (X v) := by
  have he := push_sum (pair P X) Q (fun z => g z.1 z.2)
  rw [Fintype.sum_prod_type] at he
  simp only [mul_sum, ← mul_assoc, cond_mul hQ]
  exact he
theorem condH_eq (hQ : Law Q) (P : Ω → α) (X : Ω → β) :
    condH Q P X = H Q (pair P X) - H Q P := by
  have he : condH Q P X = -(∑ v, Q v * log (cond Q P X (P v) (X v))) := by
    simp only [condH, ent, mul_neg, sum_neg_distrib,
      cond_sum hQ P X (fun p x => log (cond Q P X p x))]
  rw [he, H_eq, H_eq, neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  change Q v * log (push (pair P X) Q (pair P X v) / push P Q (P v)) = _
  rw [Real.log_div (push_pos hQ (pair P X) hv).ne' (push_pos hQ P hv).ne', mul_sub]
omit [Fintype α] [Fintype β] in
theorem left_cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    left (cond Q P (pair X Y) p) = cond Q P X p := by
  funext x
  simp only [left, cond, div_eq_mul_inv, ← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp : P v = p <;> by_cases hx : X v = x <;> simp [pair, hp, hx]
omit [Fintype α] [Fintype γ] in
theorem right_cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    right (cond Q P (pair X Y) p) = cond Q P Y p := by
  funext y
  simp only [right, cond, div_eq_mul_inv, ← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp : P v = p <;> by_cases hy : Y v = y <;> simp [pair, hp, hy]
theorem cond_mi_eq (hQ : Law Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    ∑ p, push P Q p * mi (cond Q P (pair X Y) p) =
    condH Q P X + condH Q P Y - condH Q P (pair X Y) := by
  simp only [condH, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  rw [mi_ent (hQ.cond P _ hp), left_cond, right_cond, mul_sub, mul_add]
theorem cond_subadditive (hQ : Law Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    condH Q P (pair X Y) ≤ condH Q P X + condH Q P Y := by
  rw [← sub_nonneg, ← cond_mi_eq hQ]
  apply sum_nonneg
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  exact mul_nonneg hp.le (mi_nonneg (hQ.cond P _ hp))
theorem cond_mono (hQ : Law Q) {P : Ω → α} {A : Ω → β} (X : Ω → γ)
    (h : ∀ u v, P u = P v → A u = A v) : condH Q P X ≤ condH Q A X := by
  have h1 : SameInfo (pair A P) P := by
    intro u v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp, hp⟩⟩
  have h2 : SameInfo (pair A (pair P X)) (pair P X) := by
    intro u v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp.1, hp⟩⟩
  have he := cond_subadditive hQ A P X
  rw [condH_eq hQ A (pair P X), condH_eq hQ A P, h1.H_eq, h2.H_eq] at he
  rw [condH_eq hQ P X]
  linarith only [he]
end Ternary
end
-- Ternary.Chain
noncomputable section
namespace Ternary
open Finset Real
variable {Ω α β γ α' β' τ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype α'] [Fintype β'] [Fintype τ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq α'] [DecidableEq β'] [DecidableEq τ] {Q : Ω → ℝ}
theorem mi_step (hQ : Law Q) {P : Ω → γ} {A : Ω → α} {B : Ω → β}
    {A' : Ω → α'} {B' : Ω → β'} {U X Y : Ω → τ}
    (hp : SameInfo P (pair A B))
    (ha : SameInfo A' (pair A U)) (hb : SameInfo B' (pair B Y))
    (hu : SameInfo (pair P U) (pair P X)) :
    ∑ p, push P Q p * mi (cond Q P (pair X Y) p) ≤
      mi (push (pair A' B') Q) - mi (push (pair A B) Q) := by
  have h1 := cond_mono hQ U (P := P) (A := A)
    (fun u v h => congrArg Prod.fst ((hp u v).mp h))
  have h2 := cond_mono hQ Y (P := P) (A := B)
    (fun u v h => congrArg Prod.snd ((hp u v).mp h))
  have he : SameInfo (pair A' B') (pair P (pair X Y)) := by
    intro u v
    have hp' := hp u v
    have ha' := ha u v
    have hb' := hb u v
    have hu' := hu u v
    simp only [pair, Prod.mk.injEq] at hp' ha' hb' hu' ⊢
    rw [ha', hb']
    constructor
    · rintro ⟨⟨hA,hU⟩,⟨hB,hY⟩⟩
      have h := hp'.mpr ⟨hA,hB⟩
      exact ⟨h, (hu'.mp ⟨h,hU⟩).2, hY⟩
    · rintro ⟨h, hX, hY⟩
      exact ⟨⟨(hp'.mp h).1, (hu'.mpr ⟨h,hX⟩).2⟩, (hp'.mp h).2, hY⟩
  rw [condH_eq hQ, condH_eq hQ, hu.H_eq, ← ha.H_eq] at h1
  rw [condH_eq hQ, condH_eq hQ, ← hb.H_eq] at h2
  rw [cond_mi_eq hQ, condH_eq hQ, condH_eq hQ, condH_eq hQ,
      mi_push hQ, mi_push hQ, he.H_eq, ← hp.H_eq]
  linarith only [h1, h2]
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [Fintype γ] in
theorem cond_shear (P : Ω → γ) (X Y : Ω → G) (Q : Ω → ℝ) (p : γ) :
    shear (cond Q P (pair X Y) p) = cond Q P (pair (fun v => X v + Y v) Y) p := by
  funext z
  obtain ⟨x, y⟩ := z
  simp only [shear, cond]
  congr 1
  apply sum_congr rfl
  intro v _
  by_cases h : Y v = y <;> simp [pair, h, eq_sub_iff_add_eq]
omit [Fintype γ] [DecidableEq γ] [DecidableEq G] [Fintype Ω] in
theorem SameInfo.translate (P : Ω → γ) (X : Ω → G) (c : γ → G) :
    SameInfo (pair P (fun v => X v + c (P v))) (pair P X) := by
  intro u v
  by_cases h : P u = P v <;> simp [pair, h]
end Ternary
end
-- Ternary.ModBlock
noncomputable section
namespace Ternary.ModBlock
open Finset Real
variable {p m : ℕ} [NeZero p]
def low (k : ℕ) (x : ZMod (p^m)) : ZMod (p^k) := x.val
def block (k D : ℕ) (x : ZMod (p^m)) : ZMod (p^D) := ↑(x.val / p^k)
def carry {k : ℕ} (D : ℕ) (s : ZMod (p^k) × ZMod (p^k)) : ZMod (p^D) :=
  if p^k ≤ s.1.val + s.2.val then 1 else 0
theorem low_self (x : ZMod (p^m)) : low m x = x := ZMod.natCast_zmod_val x
theorem low_add {k : ℕ} (hk : k ≤ m) (x y : ZMod (p^m)) :
    low k (x+y) = low k x + low k y := by
  unfold low
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hk)
theorem block_add {k D : ℕ} (h : k + D ≤ m) (x y : ZMod (p^m)) :
    block k D (x+y) = block k D x + block k D y + carry D (low k x, low k y) := by
  have hk : 0 < p^k := pow_pos (NeZero.pos p) _
  have hmod (a : ℕ) : a % p^m / p^k % p^D = a / p^k % p^D := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a, ← pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h)]
  have he : block k D (x+y) = (↑((x.val + y.val) / p^k) : ZMod (p^D)) := by
    unfold block
    rw [ZMod.natCast_eq_natCast_iff, ZMod.val_add]
    exact hmod _
  rw [he, Nat.add_div hk]
  simp only [block, carry, low, ZMod.val_natCast, Nat.cast_add]
  split <;> simp
omit [NeZero p] in
theorem low_split (k D : ℕ) (x y : ZMod (p^m)) :
    low (k+D) x = low (k+D) y ↔ low k x = low k y ∧ block k D x = block k D y := by
  simp only [low, block, ZMod.natCast_eq_natCast_iff, Nat.ModEq, pow_add]
  constructor
  · intro h
    have h1 := congrArg (fun a : ℕ => a % p^k) h
    have h2 := congrArg (fun a : ℕ => a / p^k) h
    simp only [Nat.mod_mul_right_mod] at h1
    simp only [Nat.mod_mul_right_div_self] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    rw [Nat.mod_mul, Nat.mod_mul (x := y.val), h1, h2]
variable {Ω : Type*}
omit [NeZero p] in
theorem low_decompose (X : Ω → ZMod (p^m)) {k l : ℕ} (hk : k ≤ l) :
    SameInfo (low l ∘ X) (pair (low k ∘ X) (block k (l-k) ∘ X)) := by
  intro u v
  simp only [Function.comp_apply, pair, Prod.mk.injEq]
  have hh := low_split k (l-k) (X u) (X v)
  rw [Nat.add_sub_of_le hk] at hh
  exact hh
theorem low_joint (X Y : Ω → ZMod (p^m)) {k : ℕ} (hk : k ≤ m) :
    SameInfo (pair (low k ∘ X) (low k ∘ Y))
      (pair (low k ∘ (fun v => X v + Y v)) (low k ∘ Y)) := by
  intro u v
  simp only [pair, Prod.mk.injEq, Function.comp_apply, low_add hk]
  by_cases h : low k (Y u) = low k (Y v) <;> simp [h]
def past (k : ℕ) (X Y : Ω → ZMod (p^m)) := pair (low k ∘ X) (low k ∘ Y)
def current (k D : ℕ) (X Y : Ω → ZMod (p^m)) := pair (block k D ∘ X) (block k D ∘ Y)
variable [Fintype Ω] {Q : Ω → ℝ}
theorem first_step (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {k l : ℕ} (hk : k ≤ l) :
    ∑ s, push (past k X Y) Q s *
        mi (cond Q (past k X Y) (current k (l-k) X Y) s) ≤
      mi (push (past l X Y) Q) - mi (push (past k X Y) Q) :=
  mi_step hQ (fun _ _ => Iff.rfl) (low_decompose X hk)
    (low_decompose Y hk) (fun _ _ => Iff.rfl)
theorem sum_step (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {k l : ℕ}
    (hk : k ≤ l) (hl : l ≤ m) :
    ∑ s, push (past k X Y) Q s *
        mi (shear (cond Q (past k X Y) (current k (l-k) X Y) s)) ≤
      mi (push (past l (fun v => X v + Y v) Y) Q) -
      mi (push (past k (fun v => X v + Y v) Y) Q) := by
  let Z := fun v => X v + Y v
  let Xb := block k (l-k) ∘ X
  let Yb := block k (l-k) ∘ Y
  have he : block k (l-k) ∘ Z =
      fun v => Xb v + Yb v + carry (l-k) (past k X Y v) := by
    funext v
    exact block_add (by omega) _ _
  have hu : SameInfo (pair (past k X Y) (block k (l-k) ∘ Z))
      (pair (past k X Y) (fun v => Xb v + Yb v)) := by
    rw [he]
    exact SameInfo.translate (past k X Y) _ (carry _)
  simp only [current, cond_shear]
  exact mi_step hQ (low_joint X Y (hk.trans hl)) (low_decompose Z hk)
    (low_decompose Y hk) hu
end Ternary.ModBlock
end
-- Ternary.Prefix
noncomputable section
namespace Ternary
open Finset Real
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {Q : Ω → ℝ}
omit [Fintype α] in
theorem push_pos_iff (hQ : Law Q) (A : Ω → α) (x : α) :
    0 < push A Q x ↔ ∃ v, A v = x ∧ 0 < Q v := by
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases he : A v = x
    · simp only [he, ite_true] at hv
      exact ⟨v, he, lt_of_le_of_ne (hQ.nonneg _) hv.symm⟩
    · simp [he] at hv
  · rintro ⟨v,rfl,hv⟩
    exact push_pos hQ A hv
omit [Fintype β] in
theorem cond_pos_iff (hQ : Law Q) (P : Ω → α) (X : Ω → β) (s : α) (x : β) :
    0 < cond Q P X s x ↔ ∃ v, P v = s ∧ X v = x ∧ 0 < Q v := by
  constructor
  · intro h
    have hx : 0 < push (pair P X) Q (s,x) := by
      by_contra! hn
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn ((hQ.push _).nonneg _)) h
    obtain ⟨v,hv,hv'⟩ := (push_pos_iff hQ _ _).mp hx
    exact ⟨v,congrArg Prod.fst hv,congrArg Prod.snd hv,hv'⟩
  · rintro ⟨v,rfl,rfl,hv⟩
    exact cond_pos hQ P X hv
theorem condH_le_card (hQ : Law Q) (P : Ω → α) (X : Ω → β) :
    condH Q P X ≤ log (Fintype.card β) := by
  have he : condH Q P X ≤ ∑ s, push P Q s * log (Fintype.card β) := by
    apply sum_le_sum
    intro s _
    rcases ((hQ.push P).nonneg s).eq_or_lt with hs | hs
    · simp [← hs]
    exact mul_le_mul_of_nonneg_left (ent_le_card (hQ.cond P X hs)) hs.le
  rwa [← sum_mul, (hQ.push P).total, one_mul] at he
variable {γ : Type*} [Fintype γ] [DecidableEq γ]
omit [Fintype α] [Fintype γ] in
theorem push_cond (P : Ω → α) (X : Ω → β) (f : β → γ) (s : α) (Q : Ω → ℝ) :
    push f (cond Q P X s) = cond Q P (f ∘ X) s := by
  funext y
  have hi (P : Prop) [Decidable P] (x z : ℝ) :
      (if P then x * z else 0) = (if P then x else 0) * z := by split <;> simp
  simp only [push, cond, div_eq_mul_inv, hi, ← sum_mul]
  congr 1
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (X v)]
  · by_cases h : P v = s <;> simp [pair, h]
  · intro x _ hx
    simp [pair, Ne.symm hx]
  · simp
theorem push_id [DecidableEq Ω] (Q : Ω → ℝ) : push id Q = Q := by
  funext v
  simp [push]
omit [Fintype α] in
theorem push_subsingleton [Subsingleton α] (hQ : Law Q) (P : Ω → α) (x : α) :
    push P Q x = 1 := by
  simp [push, Subsingleton.elim (P _) x, hQ.total]
theorem H_subsingleton [Subsingleton α] (hQ : Law Q) (P : Ω → α) :
    H Q P = 0 := by
  simp [H_eq, push_subsingleton hQ]
namespace ModBlock
variable {p m : ℕ} [NeZero p] {a : ZMod (p^m) → ℝ}
  (X Y : Ω → ZMod (p^m))
def prefixH (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  H Q (past k X Y) - H Q (low k ∘ Y)
theorem prefixH_step (hQ : Law Q) (k D : ℕ) :
    prefixH X Y Q (k+D) - prefixH X Y Q k ≤
      condH Q (past k X Y) (block k D ∘ X) := by
  let P := past k X Y
  let A := block k D ∘ X
  let B := block k D ∘ Y
  have h1 : SameInfo (past (k+D) X Y) (pair P (pair A B)) := by
    intro u v
    simp only [P, A, B, past, pair, Prod.mk.injEq, Function.comp_apply, low_split]
    exact and_and_and_comm
  have h2 : SameInfo (low (k+D) ∘ Y) (pair (low k ∘ Y) B) :=
    fun u v => by simp only [pair, Function.comp_apply, Prod.mk.injEq, low_split, B]
  have he := cond_mono hQ B (P := P) (A := low k ∘ Y)
    (fun u v h => congrArg Prod.snd h)
  rw [condH_eq hQ (low k ∘ Y) B, ← h2.H_eq] at he
  have ht := cond_subadditive hQ P A B
  rw [condH_eq hQ P (pair A B), ← h1.H_eq] at ht
  unfold prefixH
  change _ ≤ condH Q P A
  change H Q (past (k+D) X Y) - H Q (low (k+D) ∘ Y) -
    (H Q P - H Q (low k ∘ Y)) ≤ _
  linarith only [he, ht]
theorem prefixH_step_rev (hQ : Law Q) (k D : ℕ) :
    prefixH Y X Q (k+D) - prefixH Y X Q k ≤
      condH Q (past k X Y) (block k D ∘ Y) := by
  refine (prefixH_step Y X hQ k D).trans (cond_mono hQ _ ?_)
  intro u v h
  simp only [past, pair, Prod.mk.injEq] at h ⊢
  exact h.symm
def logMass (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (k : ℕ) : ℝ :=
  ∑ v, Q v * log (push (low k) a (low k (X v)))
theorem logMass_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a) (k D : ℕ) :
    (∑ s, push (past k X Y) Q s * ∑ x, cond Q (past k X Y) (block k D ∘ X) s x *
        log (cond a (low k) (block k D) s.1 x)) =
      logMass X Q a (k+D) - logMass X Q a k := by
  rw [cond_sum hQ (past k X Y) (block k D ∘ X) (fun s x => log (cond a (low k) (block k D) s.1 x)),
      logMass, logMass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  have hx := hs _ (push_pos hQ X hv)
  have he : SameInfo (low (k+D) : ZMod (p^m) → _) (pair (low k) (block k D)) :=
    fun u w => by simp only [pair, Prod.mk.injEq, low_split]
  change Q v * log (push (pair (low k) (block k D)) a (pair (low k) (block k D) (X v))
      / push (low k) a (low k (X v))) = _
  rw [Real.log_div (push_pos ha _ hx).ne' (push_pos ha _ hx).ne', mul_sub, he.mass]
theorem reference_support (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (k D : ℕ) {s : ZMod (p^k) × ZMod (p^k)} (h : 0 < push (past k X Y) Q s) :
    0 < push (low k) a s.1 ∧ Dominated (cond Q (past k X Y) (block k D ∘ X) s)
      (cond a (low k) (block k D) s.1) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := (push_pos_iff hQ _ _).mp h
    exact push_pos ha _ (hs _ (push_pos hQ X hv))
  · intro x hx
    obtain ⟨v,rfl,rfl,hv⟩ := (cond_pos_iff hQ _ _ _ _).mp hx
    exact cond_pos ha _ _ (hs _ (push_pos hQ X hv))
def potential (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (q : ℝ) (k : ℕ) : ℝ :=
  prefixH X Y Q k + q * logMass X Q a k
def score (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (q : ℝ) (k D : ℕ)
    (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  let b := cond Q (past k X Y) (block k D ∘ X) s
  ent b + q * ∑ x, b x * log (cond a (low k) (block k D) s.1 x)
theorem potential_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (q : ℝ) (k D : ℕ) :
    potential X Y Q a q (k+D) - potential X Y Q a q k ≤
      ∑ s, push (past k X Y) Q s * score X Y Q a q k D s := by
  have h1 := prefixH_step X Y hQ k D
  have h2 := logMass_step X Y hQ ha hs k D
  unfold condH at h1
  simp only [potential, score, mul_add, sum_add_distrib]
  have hr (u v : ℝ) : u * (q * v) = q * (u * v) := mul_left_comm _ _ _
  simp only [hr, ← mul_sum]
  linarith only [h1, congrArg (fun r : ℝ => q * r) h2]
theorem potential_antitone (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    {q : ℝ} (hq : 1 < q) : Antitone (potential X Y Q a q) := by
  intro k l hkl
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [← sub_nonpos]
  refine (potential_step X Y hQ ha hs q k D).trans (sum_nonpos ?_)
  intro s _
  rcases ((hQ.push (past k X Y)).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  obtain ⟨hp',hs'⟩ := reference_support X Y hQ ha hs k D hp
  have hb := hQ.cond (past k X Y) (block k D ∘ X) hp
  exact mul_nonpos_of_nonneg_of_nonpos hp.le
    ((score_le_ent (ha.cond _ _ hp') hb hs' (by linarith : 0 ≤ q)).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ent_nonneg hb)))
def info (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  mi (push (past k X Y) Q) + mi (push (past k (fun v => X v + Y v) Y) Q)
def blockInfo (Q : Ω → ℝ) (k D : ℕ) (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  let J := cond Q (past k X Y) (current k D X Y) s
  mi J + mi (shear J)
theorem info_step (hQ : Law Q) {k D : ℕ} (h : k+D ≤ m) :
    (∑ s, push (past k X Y) Q s * blockInfo X Y Q k D s) ≤
      info X Y Q (k+D) - info X Y Q k := by
  have h1 := first_step hQ X Y (Nat.le_add_right k D)
  have h2 := sum_step hQ X Y (Nat.le_add_right k D) h
  rw [Nat.add_sub_cancel_left] at h1 h2
  simp only [blockInfo, mul_add, sum_add_distrib, info]
  linarith only [h1, h2]
theorem info_nonneg (hQ : Law Q) (k : ℕ) : 0 ≤ info X Y Q k :=
  add_nonneg (mi_nonneg (hQ.push _)) (mi_nonneg (hQ.push _))
theorem info_le (hQ : Law Q) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ m) :
    info X Y Q k ≤ info X Y Q l := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← sub_nonneg]
  refine le_trans (sum_nonneg ?_) (info_step X Y hQ hl)
  intro s _
  rcases ((hQ.push (past k X Y)).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  have hj := hQ.cond _ (current k D X Y) hp
  exact mul_nonneg hp.le (add_nonneg (mi_nonneg hj) (mi_nonneg hj.shear))
def firstH {D : ℕ} (hD : 0 < D) (Q : Ω → ℝ) (k : ℕ)
    (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  ent (push (lowDigit hD) (cond Q (past k X Y) (block k D ∘ Y) s))
theorem firstH_step {D : ℕ} (hD : 0 < D) (hQ : Law Q) (k : ℕ) :
    prefixH Y X Q (k+1) - prefixH Y X Q k ≤
      ∑ s, push (past k X Y) Q s * firstH X Y hD Q k s := by
  refine (prefixH_step_rev X Y hQ k 1).trans_eq ?_
  let P := past k X Y
  have hd : SameInfo (pair P (block k 1 ∘ Y))
      (pair P (lowDigit hD ∘ block k D ∘ Y)) := by
    intro u v
    simp only [pair, Prod.mk.injEq, Function.comp_apply, block, lowDigit,
      map_natCast, ZMod.natCast_eq_natCast_iff, pow_one]
  simp only [firstH, push_cond]
  change condH Q P _ = condH Q P (lowDigit hD ∘ block k D ∘ Y)
  rw [condH_eq hQ, condH_eq hQ, hd.H_eq]
theorem prefixH_zero (hQ : Law Q) : prefixH X Y Q 0 = 0 := by
  have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  rw [prefixH, H_subsingleton hQ, H_subsingleton hQ, sub_zero]
theorem potential_zero (hQ : Law Q) (ha : Law a) (q : ℝ) : potential X Y Q a q 0 = 0 := by
  have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  have he : logMass X Q a 0 = 0 := by
    apply sum_eq_zero
    intro v _
    rw [push_subsingleton ha, log_one, mul_zero]
  rw [potential, prefixH_zero X Y hQ, he, mul_zero, zero_add]
theorem prefixH_end (Q : Ω → ℝ) :
    prefixH X Y Q m = H Q (pair X Y) - H Q Y := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  simp only [prefixH, past, he, Function.id_comp]
theorem info_end (Q : Ω → ℝ) :
    info X Y Q m = mi (push (pair X Y) Q) + mi (push (pair (fun v => X v + Y v) Y) Q) := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  simp only [info, past, he, Function.id_comp]
theorem potential_end (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a) (q : ℝ) :
    potential X Y Q a q m = log (moment q a) - kl (push X Q) (tilt q a) -
      mi (push (pair X Y) Q) := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  rw [potential, prefixH_end, mi_push hQ, ← score_identity ha (hQ.push X) hs,
      logMass, he, push_id, push_sum X Q (fun x => log (a x))]
  simp only [id_eq, H]
  ring
end ModBlock
end Ternary
end
-- Ternary.Windows
noncomputable section
namespace Ternary.ModBlock
open Finset Real
variable {p D m : ℕ} [Fact p.Prime] {q β δ d t : ℝ}
structure Control (p D : ℕ) [Fact p.Prime] (q β δ d t : ℝ) : Prop where
  length : 0 < D
  order : 1 < q
  threshold : 0 < δ
  gain : 0 < d
  penalty : 0 < t
  rigidity : ∀ J : ZMod (p^D) × ZMod (p^D) → ℝ, Law J →
    δ * log p ≤ ent (push (lowDigit length) (right J)) →
    t * (mi J + mi (shear J)) ≤ log p →
    (β+d) * D * log p ≤ (q-1) * ent (left J)
theorem exists_control (hD : 0 < D) (hq : 1 < q) (hδ : 0 < δ) (hd : 0 < d)
    (hgap : β + d < q-1) : ∃ t : ℝ, Control p D q β δ d t := by
  let ξ := 1 - (β+d)/(q-1)
  have hξ : 0 < ξ := sub_pos.mpr ((div_lt_one (sub_pos.mpr hq)).mpr hgap)
  obtain ⟨k, hk, hr⟩ := block_rigidity (p := p) hD hδ hξ
  have hp := log_prime_pos p
  refine ⟨log p / k, hD, hq, hδ, hd, div_pos hp hk, ?_⟩
  intro J hJ he hi
  have hi' : mi J + mi (shear J) ≤ k := by
    apply le_of_mul_le_mul_left _ (div_pos hp hk)
    rw [div_mul_cancel₀ _ hk.ne']
    exact hi
  have h := mul_le_mul_of_nonneg_left (hr J hJ he hi') (sub_nonneg.mpr hq.le)
  have hx : (q-1)*(1-ξ) = β+d := by
    unfold ξ
    rw [sub_sub_cancel, mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  rwa [← mul_assoc, ← mul_assoc, hx] at h
def Regular (a : ZMod (p^m) → ℝ) (D : ℕ) (q β : ℝ) : Prop :=
  ∀ k : ℕ, k+D ≤ m → ∀ s : ZMod (p^k), 0 < push (low k) a s →
    log (moment q (cond a (low k) (block k D) s)) ≤ -β * D * log p
theorem Control.point (C : Control p D q β δ d t)
    {J : ZMod (p^D) × ZMod (p^D) → ℝ} {A : ZMod (p^D) → ℝ}
    (hJ : Law J) (hA : Law A) (hs : Dominated (left J) A)
    (hcost : log (moment q A) ≤ -β * D * log p) :
    ent (left J) + q * (∑ x, left J x * log (A x)) ≤
      -(β-δ*d) * D * log p - d * D * ent (push (lowDigit C.length) (right J))
        + d * D * t * (mi J + mi (shear J)) := by
  let e := ent (push (lowDigit C.length) (right J))
  let I := mi J + mi (shear J)
  let S := ent (left J) + q * (∑ x, left J x * log (A x))
  have hp := log_prime_pos p
  have h1 : S ≤ -β * D * log p := (score_le hA hJ.left hs q).trans hcost
  have h2 : S ≤ -(q-1) * ent (left J) :=
    score_le_ent hA hJ.left hs (zero_lt_one.trans C.order).le
  have hu : e ≤ log p := by
    simpa only [ZMod.card] using ent_le_card (hJ.right.push (lowDigit C.length))
  have hv : 0 ≤ t * I :=
    mul_nonneg C.penalty.le (add_nonneg (mi_nonneg hJ) (mi_nonneg hJ.shear))
  have he := mul_pos C.threshold hp
  have h0 := mul_pos C.gain (Nat.cast_pos.mpr C.length : 0 < (D : ℝ))
  change S ≤ -(β-δ*d) * D * log p - d*D*e + d*D*t*I
  by_cases h : e ≤ δ * log p + t * I
  · linarith only [h1, mul_le_mul_of_nonneg_left h h0.le]
  · have h3 := C.rigidity J hJ (by change _ ≤ e; linarith only [h,hv])
      (by change t * I ≤ _; linarith only [h, hu, he])
    linarith only [h2, h3, mul_le_mul_of_nonneg_left hu h0.le,
      mul_nonneg h0.le hv, mul_pos h0 he]
section
variable {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ} {a : ZMod (p^m) → ℝ}
    (X Y : Ω → ZMod (p^m))
theorem Control.step (C : Control p D q β δ d t) (hQ : Law Q) (ha : Law a)
    (hs : Dominated (push X Q) a) (hc : Regular a D q β) {k : ℕ} (hk : k+D ≤ m) :
    potential X Y Q a q (k+D) - potential X Y Q a q k ≤
      -(β-δ*d)*D*log p - d*D*(prefixH Y X Q (k+1) - prefixH Y X Q k) +
      d*D*t*(info X Y Q (k+D) - info X Y Q k) := by
  let w := push (past k X Y) Q
  let S := score X Y Q a q k D
  let e := firstH X Y C.length Q k
  let I := blockInfo X Y Q k D
  let b := -(β-δ*d)*D*log p
  have hw : Law w := hQ.push _
  have hpt (s : ZMod (p^k) × ZMod (p^k)) (hp : 0 < w s) :
      S s ≤ b - d*D*e s + d*D*t*I s := by
    obtain ⟨hz, hs'⟩ := reference_support X Y hQ ha hs k D hp
    have hJ := hQ.cond (past k X Y) (current k D X Y) hp
    have hA := ha.cond (low k) (block k D) hz
    have hs'' : Dominated (left (cond Q (past k X Y) (current k D X Y) s))
        (cond a (low k) (block k D) s.1) := by
      rw [current, left_cond]
      exact hs'
    have he := C.point hJ hA hs'' (hc k hk _ hz)
    simp only [current, left_cond, right_cond] at he
    exact he
  have hsum : (∑ s, w s * S s) ≤
      (∑ s, w s) * b - d*D*(∑ s, w s * e s) + d*D*t*(∑ s, w s * I s) := by
    rw [sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro s _
    rcases (hw.nonneg s).eq_or_lt with hp | hp
    · simp [← hp]
    linarith only [mul_le_mul_of_nonneg_left (hpt s hp) hp.le]
  rw [hw.total, one_mul] at hsum
  have hd : 0 ≤ d*D := mul_nonneg C.gain.le (Nat.cast_nonneg _)
  apply (potential_step X Y hQ ha hs q k D).trans
  refine hsum.trans (add_le_add (sub_le_sub_left ?_ _) ?_)
  · exact mul_le_mul_of_nonneg_left (firstH_step X Y C.length hQ k) hd
  · exact mul_le_mul_of_nonneg_left (info_step X Y hQ hk) (mul_nonneg hd C.penalty.le)
end
theorem sliding_sum (f : ℕ → ℝ) (n D : ℕ) :
    ∑ i ∈ range n, (f (i+D) - f i) =
      ∑ i ∈ range D, (f (n+i) - f i) := by
  have ha := sum_range_add f n D
  have hb := sum_range_add f D n
  rw [Nat.add_comm D n] at hb
  rw [sum_sub_distrib, sum_sub_distrib]
  have he : ∑ i ∈ range n, f (i+D) = ∑ i ∈ range n, f (D+i) :=
    sum_congr rfl (by intro i _; rw [Nat.add_comm])
  linarith only [ha, hb, he]
theorem sliding_upper (f : ℕ → ℝ) (n D : ℕ) (h : ∀ k ≤ n+D, 0 ≤ f k ∧ f k ≤ f (n+D)) :
    ∑ i ∈ range n, (f (i+D)-f i) ≤ D * f (n+D) := by
  rw [sliding_sum]
  have hh : (∑ i ∈ range D, (f (n+i)-f i)) ≤ ∑ _i ∈ range D, f (n+D) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact (sub_le_self _ (h i (by omega)).1).trans (h (n+i) (by omega)).2
  simpa only [sum_const, card_range, nsmul_eq_mul] using hh
section
variable {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ} {a : ZMod (p^m) → ℝ}
    (X Y : Ω → ZMod (p^m))
theorem Control.total (C : Control p D q β δ d t) (hQ : Law Q) (ha : Law a)
    (hs : Dominated (push X Q) a) (hc : Regular a D q β) (hm : D ≤ m) :
    potential X Y Q a q m ≤
      -(β-δ*d)*((m : ℝ) - D)*log p -
      d * (prefixH Y X Q m - D*log p) + d*t*D*info X Y Q m := by
  let n := m-D
  have hn : n+D = m := Nat.sub_add_cancel hm
  let F := potential X Y Q a q
  let H := prefixH Y X Q
  let I := info X Y Q
  let b := -(β-δ*d)*D*log p
  have hh : ∑ i ∈ range n, (F (i+D) - F i) ≤
      ∑ i ∈ range n, (b - d*D*(H (i+1) - H i) + d*D*t*(I (i+D) - I i)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    exact C.step X Y hQ ha hs hc (by omega)
  have h0 : F 0 = 0 := potential_zero X Y hQ ha q
  have h1 : H 0 = 0 := prefixH_zero Y X hQ
  have hf : Antitone F := potential_antitone X Y hQ ha hs C.order
  have hf' := sliding_upper (fun i => -F i) n D (by
    intro i hi
    constructor
    · exact neg_nonneg.mpr ((hf (Nat.zero_le i)).trans_eq h0)
    · exact neg_le_neg (hf hi))
  have hi := sliding_upper I n D (by
    intro i hi
    exact ⟨info_nonneg X Y hQ _, info_le X Y hQ hi hn.le⟩)
  have he : H m - H n ≤ D*log p := by
    have h := (prefixH_step_rev X Y hQ n D).trans
      (condH_le_card hQ (past n X Y) (block n D ∘ Y))
    rw [hn, ZMod.card, Nat.cast_pow, log_pow] at h
    exact h
  rw [sum_add_distrib, sum_sub_distrib (fun _ => b), sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, sum_range_sub, h1, sub_zero] at hh
  rw [hn] at hi hf'
  have hf'' : D * F m ≤ ∑ i ∈ range n, (F (i+D)-F i) := by
    simp only [neg_sub_neg, mul_neg] at hf'
    simp only [sum_sub_distrib] at hf' ⊢
    linarith only [hf']
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr C.length
  have hd := mul_pos C.gain hD
  have ht := mul_le_mul_of_nonneg_left hi (mul_pos hd C.penalty).le
  have hu := mul_le_mul_of_nonneg_left he hd.le
  change F m ≤ -(β-δ*d)*((m : ℝ) - D)*log p - d*(H m - D*log p) + d*t*D*I m
  have hc' : (n : ℝ) = m - (D : ℝ) := Nat.cast_sub hm
  rw [← hc']
  apply le_of_mul_le_mul_left _ hD
  unfold b at hh
  linarith only [hh, hf'', ht, hu]
end
end Ternary.ModBlock
end
-- Ternary.Flattening
noncomputable section
namespace Ternary
open Finset Real
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
omit [AddCommGroup G] in
theorem push_pair (Q : G × G → ℝ) : push (pair Prod.fst Prod.snd) Q = Q :=
  push_id Q
theorem push_shear (Q : G × G → ℝ) :
    push (pair (fun z : G × G => z.1 + z.2) Prod.snd) Q = shear Q := by
  funext z
  obtain ⟨x,y⟩ := z
  unfold push
  rw [sum_eq_single (x-y,y)]
  · simp [pair, shear]
  · rintro ⟨u,v⟩ _ hn
    by_cases h : v = y
    · subst v
      simp [pair, show u + y ≠ x from mt eq_sub_iff_add_eq.mpr
        (fun h => hn (Prod.ext h rfl))]
    · simp [pair, h]
  · simp
omit [AddCommGroup G] in
theorem push_fst (Q : G × G → ℝ) : push Prod.fst Q = left Q := by
  rw [← left_push (Y := Prod.snd)]
  exact congrArg left (push_id Q)
omit [DecidableEq G] in
theorem gibbs_support_and_loss {a b : G → ℝ} {q : ℝ} (ha : Law a) (hb : Law b) (hq : 1 < q) :
    let Q := gibbs q a b
    Dominated (left Q) a ∧ log (moment q (convolve a b)) ≤
      log (moment q a) - kl (left Q) (tilt q a) - mi Q := by
  have hQ := gibbs_law ha hb hq
  obtain ⟨hl,hr⟩ := gibbs_support ha hb hq
  constructor
  · intro x hx
    rcases (ha.nonneg x).eq_or_lt with h | h
    · have he := hl x hx
      simp [tilt, ← h, Real.zero_rpow (by linarith : q ≠ 0)] at he
    exact h
  · have he := gibbs_identity ha hb hq
    rw [Real.log_div (moment_pos ha q).ne' (moment_pos (ha.convolve hb) q).ne'] at he
    have h1 := mul_nonneg (zero_lt_one.trans hq).le (kl_bounds hQ.right hb hr).1
    have h2 := mul_nonneg (sub_nonneg.mpr hq.le) (mi_nonneg hQ.shear)
    linarith only [he, h1, h2]
namespace ModBlock
variable {p D m : ℕ} [Fact p.Prime] {q β δ d t σ ω : ℝ}
    {a b : ZMod (p^m) → ℝ}
theorem gibbs_terminal (ha : Law a) (hb : Law b) (hq : 1 < q)
    (hcap : ∀ y, b y ≤ exp (-(ω * m * log p))) :
    let Q := gibbs q a b
    let L := log (moment q a / moment q (convolve a b))
    Dominated (push Prod.fst Q) a ∧
    info Prod.fst Prod.snd Q m ≤ L + L / (q-1) ∧
    ω*m*log p - L ≤ prefixH Prod.snd Prod.fst Q m ∧
    log (moment q (convolve a b)) ≤ potential Prod.fst Prod.snd Q a q m := by
  let Q := gibbs q a b
  have hQ : Law Q := gibbs_law ha hb hq
  obtain ⟨hs,he⟩ := gibbs_support_and_loss ha hb hq
  have hs' : Dominated (push Prod.fst Q) a := by rw [push_fst]; exact hs
  obtain ⟨hi,_,hh⟩ := gibbs_estimates ha hb hq hcap
  refine ⟨hs', ?_, ?_, ?_⟩
  · rw [info_end, push_pair, push_shear]
    exact hi
  · have hm : SameInfo (pair Prod.snd Prod.fst : ZMod (p^m) × ZMod (p^m) → _)
        (pair Prod.fst Prod.snd) := by
      intro u v
      simp only [pair, Prod.mk.injEq, and_comm]
    rw [prefixH_end, hm.H_eq, H, H, push_pair, push_fst]
    exact hh
  · rw [potential_end Prod.fst Prod.snd hQ ha hs', push_pair, push_fst]
    exact he
theorem Control.finite (C : Control p D q β δ d t) (ha : Law a) (hb : Law b)
    (hm : D ≤ m) (hc : Regular a D q β)
    (hglobal : -σ * m * log p ≤ log (moment q a))
    (hcap : ∀ y, b y ≤ exp (-(ω * m * log p))) :
    ((β + (ω-δ)*d - σ)*m - (β-δ*d+d)*D)*log p ≤
      (1+d+d*t*D*(1+(q-1)⁻¹)) * log (moment q a / moment q (convolve a b)) := by
  let Q := gibbs q a b
  let L := log (moment q a / moment q (convolve a b))
  have hQ : Law Q := gibbs_law ha hb C.order
  obtain ⟨hs, hi, hh, hf⟩ := gibbs_terminal ha hb C.order hcap
  have h := hf.trans (C.total Prod.fst Prod.snd hQ ha hs hc hm)
  have he : L = log (moment q a) - log (moment q (convolve a b)) :=
    Real.log_div (moment_pos ha q).ne' (moment_pos (ha.convolve hb) q).ne'
  have h1 := mul_le_mul_of_nonneg_left hh C.gain.le
  have h2 := mul_le_mul_of_nonneg_left hi
    (mul_nonneg (mul_pos C.gain C.penalty).le (Nat.cast_nonneg D))
  change _ ≤ _ * L
  change d * (ω*m*log p - L) ≤ d * prefixH Prod.snd Prod.fst Q m at h1
  change d*t*D*info Prod.fst Prod.snd Q m ≤ d*t*D*(L + L / (q-1)) at h2
  rw [div_eq_mul_inv L] at h2
  linarith only [h, h1, h2, he, hglobal]
theorem prime_real_pos (p : ℕ) [hp : Fact p.Prime] : 0 < (p : ℝ) :=
  Nat.cast_pos.mpr hp.out.pos
private theorem exp_gain {c : ℝ} (ha : Law a) (hb : Law b)
    (h : c*m*log p ≤ log (moment q a / moment q (convolve a b))) :
    moment q (convolve a b) ≤ (p : ℝ) ^ (-(c*m)) * moment q a := by
  have h1 := moment_pos ha q
  have h2 := moment_pos (ha.convolve hb) q
  have hp := prime_real_pos p
  have hr := rpow_pos_of_pos hp (-(c*(m : ℝ)))
  apply (Real.log_le_log_iff h2 (mul_pos hr h1)).mp
  rw [Real.log_mul hr.ne' h1.ne', Real.log_rpow hp]
  rw [Real.log_div h1.ne' h2.ne'] at h
  linarith only [h]
theorem Control.uniform (C : Control p D q β δ d t) (hgap : σ < β + (ω-δ)*d) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a b : ZMod (p^m) → ℝ,
      Law a → Law b → Regular a D q β → -σ*m*log p ≤ log (moment q a) →
      (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
      moment q (convolve a b) ≤ (p : ℝ) ^ (-(c*m)) * moment q a := by
  let A := β + (ω-δ)*d - σ
  let B := 1+d+d*t*D*(1+(q-1)⁻¹)
  let K := (β-δ*d+d)*D
  have hA : 0 < A := sub_pos.mpr hgap
  have hB : 0 < B := add_pos (add_pos one_pos C.gain)
    (mul_pos (mul_pos (mul_pos C.gain C.penalty) (Nat.cast_pos.mpr C.length))
      (add_pos one_pos (inv_pos.mpr (sub_pos.mpr C.order))))
  obtain ⟨N,hN⟩ := exists_nat_gt (K / (A/2))
  refine ⟨A / 2 / B, div_pos (half_pos hA) hB, max D N, ?_⟩
  intro m hm a b ha hb hc hglobal hcap
  have hcap' (y) : b y ≤ exp (-(ω*m*log p)) := by
    have h := hcap y
    rw [Real.rpow_def_of_pos (prime_real_pos p), mul_neg, mul_comm (log p)] at h
    exact h
  have h := C.finite ha hb ((le_max_left _ _).trans hm) hc hglobal hcap'
  have hlarge : K ≤ m * (A/2) := by
    apply (div_le_iff₀ (half_pos hA)).mp
    exact hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
  apply exp_gain ha hb
  apply le_of_mul_le_mul_left _ hB
  change B * (A / 2 / B * m * log p) ≤ B * _
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hB.ne']
  change (A*m-K)*log p ≤ B * _ at h
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hlarge])
    (log_prime_pos p).le) h
theorem affine_moment (q : ℝ) (a b : ZMod (p^m) → ℝ)
    (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)) :
    moment q (convolve (fun x => a (u.val * x + v)) b) =
    moment q (convolve a (b ∘ (Units.mulLeft u).symm)) := by
  let e := (Units.mulLeft u).trans (Equiv.addRight v)
  unfold moment
  rw [← Equiv.sum_comp e (fun x => convolve a (b ∘ (Units.mulLeft u).symm) x ^ q)]
  apply sum_congr rfl
  intro x _
  congr 1
  unfold convolve left
  rw [← Equiv.sum_comp (Units.mulLeft u)
    (fun y => shear (independent a (b ∘ (Units.mulLeft u).symm)) (e x,y))]
  apply sum_congr rfl
  intro y _
  simp only [shear, independent, Function.comp_apply, Equiv.symm_apply_apply]
  change a (u.val * (x-y) + v) * b y = a (u.val*x+v-u.val*y) * b y
  congr 2
  ring
end ModBlock
end Ternary
end
-- Ternary.Tower
noncomputable section
namespace Ternary
open Finset Real Filter
open scoped Topology
variable {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
  [DecidableEq α] [DecidableEq γ]
omit [Fintype γ] in
theorem push_push (X : Ω → α) (f : α → γ) (a : Ω → ℝ) :
    push f (push X a) = push (f ∘ X) a := by
  funext y
  have h := push_sum X a (fun x => if f x = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  exact h
omit [Fintype α] in
theorem push_equiv (e : Ω ≃ α) (a : Ω → ℝ) (x : Ω) :
    push e a (e x) = a x := by
  classical
  simp [push, e.injective.eq_iff]
theorem moment_equiv (e : Ω ≃ α) (a : Ω → ℝ) (q : ℝ) :
    moment q (push e a) = moment q a := by
  unfold moment
  rw [← Equiv.sum_comp e (fun x => push e a x ^ q)]
  simp only [push_equiv]
namespace ModBlock
variable {p D k m : ℕ} [Fact p.Prime] {q : ℝ}
abbrev Family (p : ℕ) := (m : ℕ) → ZMod (p^m) → ℝ
structure Tower (ν : Family p) (q : ℝ) : Prop where
  law : ∀ m, Law (ν m)
  compatible : ∀ {k m : ℕ}, k ≤ m → push (low k) (ν m) = ν k
  local_bound : ∀ k D : ℕ, ∀ s : ZMod (p^k), 0 < ν k s →
    moment q (cond (ν (k+D)) (low k) (block k D) s) ≤ moment q (ν D)
variable {ν : Family p}
def splitEquiv (p k D : ℕ) [Fact p.Prime] : ZMod (p^(k+D)) ≃ ZMod (p^k) × ZMod (p^D) :=
  Equiv.ofBijective (pair (low k) (block k D)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y h
      have he := (low_split k D x y).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simpa only [low_self] using he
    · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, pow_add])
theorem Tower.cond_restrict (T : Tower ν q) (hk : k+D ≤ m) :
    cond (ν m) (low k) (block k D) =
      cond (ν (k+D)) (low k) (block k D) := by
  have h : pair (low k) (block k D) ∘ (low (k+D) : ZMod (p^m) → _) =
      pair (low k) (block k D) := by
    funext x
    simp only [Function.comp_apply, pair, low, block, ZMod.val_natCast, pow_add,
      Nat.mod_mul_right_div_self, ZMod.natCast_mod, Prod.mk.injEq, and_true]
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mul_right_mod _ _ _
  have he := congrArg (push (pair (low k) (block k D))) (T.compatible hk)
  rw [push_push, h] at he
  funext s x
  rw [cond, cond, he, T.compatible (show k ≤ m by omega), T.compatible (Nat.le_add_right k D)]
theorem Tower.regular (T : Tower ν q) {β : ℝ}
    (hD : log (moment q (ν D)) ≤ -β*D*log p) (m : ℕ) : Regular (ν m) D q β := by
  intro k hk s hs
  rw [T.cond_restrict hk]
  rw [T.compatible (show k ≤ m by omega)] at hs
  have hs' : 0 < push (low k) (ν (k+D)) s := by
    rw [T.compatible (Nat.le_add_right k D)]
    exact hs
  exact (Real.log_le_log (moment_pos ((T.law _).cond _ _ hs') q)
    (T.local_bound k D s hs)).trans hD
end ModBlock
end Ternary
end
-- Ternary.Mixtures
noncomputable section
namespace Ternary
open Finset Real
variable {ι α : Type*} [Fintype ι] [Fintype α] {q : ℝ}
theorem mixture_of_permutations {a : α → ℝ} (ha : Law a) (hq : 1 < q)
    {w : ι → ℝ} (hw : Law w) (e : ι → Equiv.Perm α) :
    moment q (fun x => ∑ i, w i * a (e i x)) ≤ moment q a := by
  have ht (x : α) : (∑ i, w i * a (e i x)) ^ q ≤ ∑ i, w i * a (e i x) ^ q := by
    exact (convexOn_rpow hq.le).map_sum_le (t := univ) (w := w)
      (p := fun i => a (e i x)) (fun i _ => hw.nonneg i) hw.total (fun _ _ => ha.nonneg _)
  refine (sum_le_sum (s := univ) (fun x _ => ht x)).trans_eq ?_
  rw [sum_comm]
  have he (i : ι) : ∑ x, w i * a (e i x) ^ q = w i * moment q a := by
    rw [← mul_sum]
    exact congrArg (w i * ·) (Equiv.sum_comp (e i) (fun x => a x ^ q))
  simp only [he, ← sum_mul, hw.total, one_mul]
theorem moment_le_mass {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hq : 1 < q) :
    moment q w ≤ (∑ i, w i)^q := by
  let S := ∑ i, w i
  have he (x : ℝ) (hx : 0 ≤ x) : x^q = x ^ (q-1) * x := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), mul_zero]
    rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
  have ht (i : ι) : w i ^ q ≤ S ^ (q-1) * w i := by
    rw [he (w i) (hw i)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (hw i)
      (single_le_sum (fun j _ => hw j) (mem_univ i)) (sub_nonneg.mpr hq.le)) (hw i)
  refine (sum_le_sum (s := univ) (fun i _ => ht i)).trans_eq ?_
  rw [← mul_sum]
  exact (he S (sum_nonneg fun i _ => hw i)).symm
theorem moment_push_ge [DecidableEq α] {w : ι → ℝ} (hw : Law w)
    (hq : 1 < q) (f : ι → α) : moment q w ≤ moment q (push f w) := by
  have hpt (x : α) : moment q (fun i => if f i = x then w i else 0) ≤ push f w x ^ q := by
    apply moment_le_mass _ hq
    intro i
    split
    · exact hw.nonneg _
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum (s := univ) (fun x _ => hpt x))
  unfold moment
  rw [sum_comm (f := fun x i => (if f i = x then w i else 0)^q)]
  have he (P : Prop) [Decidable P] (x : ℝ) :
      (if P then x else 0)^q = if P then x^q else 0 := by
    split <;> simp [Real.zero_rpow (by linarith : q ≠ 0)]
  simp [he]
theorem moment_recombine {w : ι → ℝ} {P : ι → α → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hP : ∀ i, Law (P i)) (hq : 1 < q) :
    moment q (fun x => ∑ i, w i * P i x) ≤
      (Fintype.card ι : ℝ) ^ (q-1) * ∑ i, w i ^ q * moment q (P i) := by
  have hpt (x : α) : (∑ i, w i * P i x)^q ≤
      (Fintype.card ι : ℝ) ^ (q-1) * ∑ i, w i ^ q * P i x ^ q := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow univ (fun i => w i * P i x) hq.le
    simpa only [abs_of_nonneg (mul_nonneg (hw _) ((hP _).nonneg _)), card_univ,
      Real.mul_rpow (hw _) ((hP _).nonneg _)] using h
  refine (sum_le_sum (s := univ) (fun x _ => hpt x)).trans_eq ?_
  rw [← mul_sum, sum_comm]
  simp only [moment, ← mul_sum]
namespace ModBlock
variable {p : ℕ} [Fact p.Prime] {ν : Family p}
end ModBlock
end Ternary
end
-- Ternary.Grouped
noncomputable section
namespace Ternary.ModBlock
open Finset Real
variable {p n m r : ℕ} [Fact p.Prime] {ν : Family p} {q ω F R : ℝ}
def Component (ν : Family p) (q : ℝ) (m : ℕ) (P : ZMod (p^m) → ℝ) (E : ℝ) : Prop :=
  (E = 1 ∧ moment q P ≤ moment q (ν m)) ∨
    ∃ (ρ : ZMod (p^m) → ℝ) (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
    Law ρ ∧ P = convolve (fun x => ν m (u.val*x + v)) ρ ∧ E = moment q ρ
def Grouped (ν : Family p) (q : ℝ) (n m r : ℕ) (R : ℝ) : Prop :=
  ∃ (w : ZMod (p^n) → Fin r → ℝ) (P : ZMod (p^n) → Fin r → ZMod (p^m) → ℝ)
    (E : ZMod (p^n) → Fin r → ℝ),
    (∀ y i, 0 ≤ w y i) ∧ (∀ y, ∑ i, w y i = ν n y) ∧
    (∀ y i, Law (P y i)) ∧
    (∀ y i, Component ν q m (P y i) (E y i)) ∧
    (∀ y z, push (splitEquiv p n m) (ν (n+m)) (y,z) = ∑ i, w y i * P y i z) ∧
    (∑ y, ∑ i, (w y i)^q * E y i) ≤ R
theorem heavy_charge {ρ : ZMod (p^m) → ℝ} (hρ : Law ρ) (hq : 1 < q)
    (h : ¬∀ y, ρ y ≤ (p : ℝ) ^ (-(ω*m))) :
    1 ≤ (p : ℝ) ^ (q*ω*m) * moment q ρ := by
  push Not at h
  obtain ⟨y,hy⟩ := h
  have hp := prime_real_pos p
  have hl : ((p : ℝ) ^ (-(ω*m))) ^ q ≤ moment q ρ :=
    (rpow_le_rpow (rpow_nonneg hp.le _) hy.le (zero_lt_one.trans hq).le).trans
      (single_le_sum (f := fun x => ρ x ^ q)
        (fun x _ => rpow_nonneg (hρ.nonneg x) _) (mem_univ y))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (rpow_nonneg hp.le (q*ω*m)))
  rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp,
    show q*ω*m + -(ω*m)*q = 0 by ring, Real.rpow_zero]
def FlatAt (ν : Family p) (q ω F : ℝ) (m : ℕ) : Prop :=
  ∀ (b : ZMod (p^m) → ℝ) (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
    Law b → (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
    moment q (convolve (fun x => ν m (u.val*x+v)) b) ≤ F * moment q (ν m)
theorem Component.bound (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω) (hF : 0 ≤ F)
    (hf : FlatAt ν q ω F m) {P : ZMod (p^m) → ℝ} {E : ℝ} (h : Component ν q m P E) :
    moment q P ≤ (F + (p : ℝ) ^ (q*ω*m) * E) * moment q (ν m) := by
  have hz := moment_pos (T.law m) q
  have hp := prime_real_pos p
  rcases h with ⟨rfl, ht⟩ | ⟨ρ,u,v,hρ,rfl,rfl⟩
  · rw [mul_one]
    have h1 : 1 ≤ (p : ℝ) ^ (q*ω*m) :=
      one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
        (mul_nonneg (mul_pos (zero_lt_one.trans hq) hω).le (Nat.cast_nonneg m))
    exact ht.trans (le_mul_of_one_le_left hz.le (h1.trans (le_add_of_nonneg_left hF)))
  · by_cases hc : ∀ y, ρ y ≤ (p : ℝ) ^ (-(ω*m))
    · exact (hf ρ u v hρ hc).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (rpow_nonneg hp.le _) (moment_pos hρ q).le)) hz.le)
    · have hb := heavy_charge hρ hq hc
      refine le_trans ?_ (le_mul_of_one_le_left hz.le
        (hb.trans (le_add_of_nonneg_left hF)))
      rw [affine_moment]
      let b := ρ ∘ (Units.mulLeft u).symm
      have hB : Law b := ⟨fun _ => hρ.nonneg _, (Equiv.sum_comp _ ρ).trans hρ.total⟩
      have hg := gibbs_nonneg (T.law m) hB hq
      have hc' := moment_pos ((T.law m).convolve hB) q
      rw [Real.log_div hz.ne' hc'.ne', sub_nonneg] at hg
      exact (Real.log_le_log_iff hc' hz).mp hg
theorem Grouped.bound (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω) (hF : 0 ≤ F)
    (hf : FlatAt ν q ω F m) (h : Grouped ν q n m r R) :
    moment q (ν (n+m)) ≤
      (r : ℝ)^(q-1) * ((F * moment q (ν n) + (p : ℝ)^(q*ω*m) * R) * moment q (ν m)) := by
  obtain ⟨w,P,E,hw,hs,hP,hcomp,he,hR⟩ := h
  let B := (p : ℝ)^(q*ω*m)
  let Z := moment q (ν m)
  have hB : 0 ≤ B := rpow_nonneg (prime_real_pos p).le _
  have hZ : 0 ≤ Z := (moment_pos (T.law m) q).le
  have hmass : ∑ y, ∑ i, (w y i)^q ≤ moment q (ν n) := by
    apply sum_le_sum
    intro y _
    rw [← hs]
    exact moment_le_mass (hw y) hq
  have hc : ∑ y, ∑ i, w y i ^ q * moment q (P y i) ≤
      (F * (∑ y, ∑ i, w y i ^ q) + B * (∑ y, ∑ i, w y i ^ q * E y i)) * Z := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro y _
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    have hb : moment q (P y i) ≤ (F + B * E y i) * Z :=
      (hcomp y i).bound T hq hω hF hf
    linarith only [mul_le_mul_of_nonneg_left hb (rpow_nonneg (hw y i) q)]
  have hu := hc.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hmass hF)
      (mul_le_mul_of_nonneg_left hR hB)) hZ)
  rw [← moment_equiv (splitEquiv p n m), moment, Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (rpow_nonneg (Nat.cast_nonneg r) (q-1)))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  simp only [he]
  simpa only [moment, Fintype.card_fin] using moment_recombine (hw y) (hP y) hq
end Ternary.ModBlock
end
-- Ternary.GroupedRate
noncomputable section
namespace Ternary.ModBlock
open Finset Real Filter
open scoped Topology
variable {p n m K L : ℕ} [Fact p.Prime] {ν : Family p}
    {q ω h c η : ℝ}
theorem polynomial_loss (p K : ℕ) [Fact p.Prime] (hq : 1 < q) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, log 3 + (q-1)*log ((K*n+2 : ℕ) : ℝ) ≤ η*n*log p := by
  have hp := log_prime_pos p
  have hq' := sub_pos.mpr hq
  let d := η * log p / 2
  let B := (q-1)*((K : ℝ)+2)
  let ε := d / B
  have hd : 0 < d := half_pos (mul_pos hη hp)
  have hB : 0 < B := mul_pos hq' (by positivity)
  have he : 0 < ε := div_pos hd hB
  have he' : B * ε = d := mul_div_cancel₀ _ hB.ne'
  let A := log 3 - (q-1)*log ε
  obtain ⟨N,hN⟩ := exists_nat_gt (A / d)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn'
  have hlarge : A < n*d := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  let x := ((K*n+2 : ℕ) : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ ((K : ℝ)+2)*n := by
    unfold x
    push_cast
    linarith only [hn1]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos he hx)
  rw [Real.log_mul he.ne' hx.ne'] at hlog
  have hu := mul_le_mul_of_nonneg_left
    (hlog.trans (sub_le_self _ zero_le_one)) hq'.le
  have hv := mul_le_mul_of_nonneg_left hx' (mul_pos hq' he).le
  have hw : (q-1)*((K : ℝ)+2)*ε*n = η*log p/2*n :=
    congrArg (fun z : ℝ => z * n) he'
  change log 3 + (q-1)*log x ≤ _
  unfold A d at hlarge
  linarith only [hu, hv, hw, hlarge]
end Ternary.ModBlock
end
-- Ternary.Peak
noncomputable section
namespace Ternary
open Finset Real Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} {q : ℝ}
def peak (a : ι → ℝ) : ℝ := univ.sup' univ_nonempty a
theorem peak_pos (ha : Law a) : 0 < peak a := by
  obtain ⟨i,hi⟩ := ha.exists_pos
  exact hi.trans_le (le_sup' a (mem_univ i))
theorem peak_sandwich (ha : Law a) (hq : 1 < q) :
    peak a ^ q ≤ moment q a ∧ moment q a ≤ peak a ^ (q-1) := by
  constructor
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' univ_nonempty a
    unfold peak
    rw [he]
    exact single_le_sum (fun j _ => rpow_nonneg (ha.nonneg j) _) hi
  · have hpt (i : ι) : a i ^ q ≤ a i * peak a ^ (q-1) := by
      rcases (ha.nonneg i).eq_or_lt with h | h
      · simp [← h, Real.zero_rpow (by linarith : q ≠ 0)]
      have ht : a i ^ (q-1) ≤ peak a ^ (q-1) :=
        rpow_le_rpow h.le (le_sup' a (mem_univ i)) (sub_nonneg.mpr hq.le)
      have hh := mul_le_mul_of_nonneg_left ht h.le
      rwa [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne'] at hh
    refine (sum_le_sum (s := univ) (fun i _ => hpt i)).trans_eq ?_
    rw [← sum_mul, ha.total, one_mul]
namespace ModBlock
variable {p : ℕ} [Fact p.Prime] {ν : Family p}
end ModBlock
end Ternary
end
-- Ternary.FiniteWords
noncomputable section
namespace Ternary.ModBlock
open Finset Real Filter
open scoped Topology
variable {I : Type*} [Fintype I] {weights : I → ℝ} {q : ℝ}
  {p n m r K L : ℕ} [Fact p.Prime] {ν : Family p}
def iid (weights : I → ℝ) (n : ℕ) (v : Fin n → I) : ℝ :=
  ∏ j, weights (v j)
theorem iid_law (hw : Law weights) (n : ℕ) : Law (iid weights n) where
  nonneg _ := prod_nonneg fun _ _ => hw.nonneg _
  total := by
    unfold iid
    rw [← Fintype.prod_sum (fun _ : Fin n => weights)]
    simp [hw.total]
theorem iid_moment (hw : Law weights) (n : ℕ) (q : ℝ) :
    moment q (iid weights n) = moment q weights ^ n := by
  have he (v : Fin n → I) : iid weights n v ^ q = ∏ j, weights (v j)^q :=
    (Real.finsetProd_rpow univ _ (fun _ _ => hw.nonneg _) q).symm
  simp only [moment, he]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i => weights i ^ q)]
  simp
structure AffineStep (weights : I → ℝ) (ν : Family p) (n m r : ℕ) where
  y : (Fin n → I) → ZMod (p^n)
  label : (Fin n → I) → Fin r
  offset : (Fin n → I) → ZMod (p^m)
  unit : ZMod (p^n) × Fin r → (ZMod (p^m))ˣ
  low_law : push y (iid weights n) = ν n
  high_law : ∀ a z, push (splitEquiv p n m) (ν (n+m)) (a,z) =
    ∑ i, ∑ x, push (pair (pair y label) offset) (iid weights n) ((a,i),x) *
      ν m ((unit (a,i)).val * (z-x))
namespace AffineStep
variable (S : AffineStep weights ν n m r)
def J := push (pair (pair S.y S.label) S.offset) (iid weights n)
def mass := push (pair S.y S.label) (iid weights n)
theorem joint_law (hw : Law weights) : Law S.J := (iid_law hw n).push _
theorem mass_sum (a : ZMod (p^n)) : ∑ i, S.mass (a,i) = ν n a := by
  change left (push (pair S.y S.label) (iid weights n)) a = _
  rw [left_push, S.low_law]
theorem joint_sum (s : ZMod (p^n) × Fin r) : ∑ x, S.J (s,x) = S.mass s := by
  change left (push (pair (pair S.y S.label) S.offset) (iid weights n)) s = _
  rw [left_push]
  rfl
include S in
theorem local_bound (hw : Law weights) (ha : Law (ν m)) (hq : 1 < q)
    (hc : push (low n) (ν (n+m)) = ν n) (a : ZMod (p^n)) (h : 0 < ν n a) :
    moment q (cond (ν (n+m)) (low n) (block n m) a) ≤ moment q (ν m) := by
  let w := fun i : Fin r × ZMod (p^m) => S.J ((a,i.1),i.2) / ν n a
  let e := fun i : Fin r × ZMod (p^m) =>
    (Equiv.addRight (-i.2)).trans (Units.mulLeft (S.unit (a,i.1)))
  have ht : Law w := by
    refine ⟨fun i => div_nonneg ((S.joint_law hw).nonneg _) h.le, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [w, div_eq_mul_inv, ← sum_mul, S.joint_sum, S.mass_sum,
      mul_inv_cancel₀ h.ne']
  have he : cond (ν (n+m)) (low n) (block n m) a =
      fun z => ∑ i, w i * ν m (e i z) := by
    funext z
    rw [cond, hc, Fintype.sum_prod_type]
    change push (splitEquiv p n m) (ν (n+m)) (a,z) / ν n a = _
    rw [S.high_law]
    simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    change S.J ((a,i),x) * ν m ((S.unit (a,i)).val * (z-x)) * (ν n a)⁻¹ =
      (S.J ((a,i),x) / ν n a) * ν m ((S.unit (a,i)).val * (z + -x))
    rw [sub_eq_add_neg]
    ring
  rw [he]
  exact mixture_of_permutations ha hq ht e
end AffineStep
end Ternary.ModBlock
end
-- Ternary.AffineCode
noncomputable section
namespace Ternary.ModBlock
open Finset Real Filter
open scoped Topology
variable {I : Type*} [Fintype I] {weights : I → ℝ} {q : ℝ}
  {p n m K L : ℕ} [Fact p.Prime]
omit [Fintype I] in
theorem iid_append (weights : I → ℝ) (v : Fin n → I) (w : Fin m → I) :
    iid weights (n+m) (Fin.append v w) = iid weights n v * iid weights m w := by
  rw [iid, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl
structure AffineCode (I : Type*) (p K : ℕ) where
  code : ∀ n, (Fin n → I) → ZMod (p^n)
  label : ∀ n, (Fin n → I) → Fin (K*n+2)
  offset : ∀ n m, (Fin n → I) → ZMod (p^m)
  unit : ∀ n m, ZMod (p^n) × Fin (K*n+2) → (ZMod (p^m))ˣ
  low_step : ∀ n m (v : Fin n → I) (w : Fin m → I),
    low n (code (n+m) (Fin.append v w)) = code n v
  high_step : ∀ n m (v : Fin n → I) (w : Fin m → I),
    (unit n m (code n v, label n v)).val *
      (block n m (code (n+m) (Fin.append v w)) - offset n m v) = code m w
namespace AffineCode
variable (C : AffineCode I p K)
def dist (weights : I → ℝ) : Family p := fun n => push (C.code n) (iid weights n)
theorem dist_law (hw : Law weights) (n : ℕ) : Law (C.dist weights n) :=
  (iid_law hw n).push _
theorem compatible (hw : Law weights) {n m : ℕ} (h : n ≤ m) :
    push (low n) (C.dist weights m) = C.dist weights n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dist, push_push]
  funext a
  unfold push
  rw [← Equiv.sum_comp (Fin.appendEquiv n d (α := I)), Fintype.sum_prod_type]
  change _ = ∑ v, if C.code n v = a then iid weights n v else 0
  apply sum_congr rfl
  intro v _
  change (∑ w, if low n (C.code (n+d) (Fin.append v w)) = a then
    iid weights (n+d) (Fin.append v w) else 0) = _
  by_cases hv : C.code n v = a <;> simp [C.low_step, hv, iid_append, ← mul_sum,
    (iid_law hw d).total]
theorem split_distribution (weights : I → ℝ) (n m : ℕ)
    (a : ZMod (p^n)) (z : ZMod (p^m)) :
    push (splitEquiv p n m) (C.dist weights (n+m)) (a,z) =
      ∑ v, iid weights n v * (if C.code n v = a then
        C.dist weights m ((C.unit n m (a,C.label n v)).val * (z-C.offset n m v)) else 0) := by
  rw [dist, push_push, push, ← Equiv.sum_comp (Fin.appendEquiv n m (α := I)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  change (∑ w, if (low n (C.code (n+m) (Fin.append v w)),
    block n m (C.code (n+m) (Fin.append v w))) = (a,z) then
    iid weights (n+m) (Fin.append v w) else 0) = _
  by_cases hv : C.code n v = a
  · rw [← hv]
    simp only [C.low_step, Prod.mk.injEq, true_and, ite_true, iid_append]
    rw [dist, push, mul_sum]
    apply sum_congr rfl
    intro w _
    have he : block n m (C.code (n+m) (Fin.append v w)) = z ↔
        C.code m w = (C.unit n m (C.code n v,C.label n v)).val * (z-C.offset n m v) := by
      rw [← C.high_step n m v w]
      exact ⟨fun h => by rw [h], fun h =>
        sub_left_inj.mp ((C.unit n m (C.code n v,C.label n v)).isUnit.mul_left_cancel h)⟩
    simp only [he, mul_ite, mul_zero]
  · simp [hv, C.low_step]
def step (weights : I → ℝ) (n m : ℕ) :
    AffineStep weights (C.dist weights) n m (K*n+2) where
  y := C.code n
  label := C.label n
  offset := C.offset n m
  unit := C.unit n m
  low_law := rfl
  high_law := by
    intro a z
    rw [C.split_distribution]
    let g := fun b : (ZMod (p^n) × Fin (K*n+2)) × ZMod (p^m) =>
      if b.1.1 = a then C.dist weights m
        ((C.unit n m (a,b.1.2)).val * (z-b.2)) else 0
    have he := push_sum (pair (pair (C.code n) (C.label n)) (C.offset n m)) (iid weights n) g
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
    simp only [g, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] at he
    simp only [pair, mul_ite, mul_zero] at he ⊢
    exact he.symm
theorem tower (hw : Law weights) (hq : 1 < q) : Tower (C.dist weights) q := by
  refine ⟨C.dist_law hw, C.compatible hw, ?_⟩
  intro k D
  exact (C.step weights k D).local_bound hw (C.dist_law hw D) hq
    (C.compatible hw (Nat.le_add_right k D))
end AffineCode
end Ternary.ModBlock
end
-- Ternary.Syracuse
noncomputable section
namespace Ternary.Syracuse
open Words Filter
open scoped Topology
variable {K n m : ℕ}
def letters (v : Fin n → Fin K) : List ℕ :=
  (List.ofFn (fun i => (v i).val + 1)).reverse
@[simp] theorem length_letters (v : Fin n → Fin K) : (letters v).length = n := by
  simp [letters]
theorem valid_letters (v : Fin n → Fin K) : Valid (letters v) := by
  intro e he
  simp only [letters,List.mem_reverse,List.mem_ofFn] at he
  obtain ⟨i,rfl⟩ := he
  omega
theorem sum_letters (v : Fin n → Fin K) : (letters v).sum ≤ K * n := by
  have h : ∀ e ∈ letters v, e ≤ K := by
    intro e he
    simp only [letters,List.mem_reverse,List.mem_ofFn] at he
    obtain ⟨i,rfl⟩ := he
    exact (v i).isLt
  simpa [smul_eq_mul, Nat.mul_comm] using (letters v).sum_le_card_nsmul K h
theorem letters_injective : Function.Injective (letters (n := n) (K := K)) := by
  intro u v h
  rw [letters,letters,List.reverse_inj,List.ofFn_inj] at h
  exact funext fun i => Fin.ext (Nat.succ.inj (congrFun h i))
theorem letters_append (v : Fin n → Fin K) (w : Fin m → Fin K) :
    letters (Fin.append v w) = letters w ++ letters v := by
  unfold letters
  rw [List.ofFn_add,List.reverse_append]
  have h (i : Fin n) : Fin.append v w (Fin.castLE (Nat.le_add_right n m) i) = v i :=
    Fin.append_left v w i
  simp only [h,Fin.append_right]
private theorem lower (u v : List ℕ) (hv : v.length = n) :
    ModBlock.low n (residue (n+m) (u ++ v)) = residue n v := by
  subst n
  change (↑(low (v.length + m) (u ++ v)) : ZMod (3 ^ v.length)) = residue v.length v
  rw [split_low, low_append, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    zero_mul,add_zero,low,ZMod.natCast_zmod_val]
private theorem upper (u v : List ℕ) (hv : v.length = n) :
    (↑(2 ^ v.sum : ℕ) : ZMod (3 ^ m)) *
      (ModBlock.block n m (residue (n+m) (u ++ v)) -
        (↑(high n m v) : ZMod (3 ^ m))) = residue m u := by
  subst n
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr (high_congr m u v)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, low, ZMod.natCast_zmod_val] at h
  change _ * ((↑(high v.length m (u ++ v)) : ZMod (3 ^ m)) - _) = _
  rw [mul_sub, h, add_comm, add_sub_cancel_right]
def model (K : ℕ) : ModBlock.AffineCode (Fin K) 3 K where
  code n v := residue n (letters v)
  label _ v := ⟨(letters v).sum, by have := sum_letters v; omega⟩
  offset n m v := ↑(high n m (letters v))
  unit _ m z := (unit_two m z.2.val).unit
  low_step := by
    intro n m v w
    rw [letters_append]
    exact lower _ _ (length_letters v)
  high_step := by
    intro n m v w
    rw [letters_append]
    exact upper _ _ (length_letters v)
end Ternary.Syracuse
end
-- Ternary.Envelope
noncomputable section
namespace Ternary.ModBlock
open Real
variable {p : ℕ} [Fact p.Prime] {q σ ω : ℝ}
theorem envelope_affine (A : ∀ m : ℕ, (ZMod (p^m) → ℝ) → Prop)
    (hq : 1 < q) (hσ : σ < q-1) (hω : 0 < ω)
    (whole : ∀ β : ℝ, β < σ → ∃ N : ℕ, ∀ m ≥ N, ∀ a, A m a →
      log (moment q a) ≤ -β * m * log p)
    (windows : ∀ β : ℝ, β < σ → ∃ D : ℕ, 0 < D ∧ ∀ m ≥ D, ∀ a, A m a →
      Regular a D q β) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ a b : ZMod (p^m) → ℝ,
      A m a → Law a → Law b → (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
      ∀ (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
      log (moment q (convolve (fun x => a (u.val*x+v)) b)) ≤ -(σ+c) * m * log p := by
  let d := (q-1-σ)/2
  let δ := ω/2
  let β := σ - ω*d/4
  let τ := σ + ω*d/8
  have hd : 0 < d := half_pos (sub_pos.mpr hσ)
  have hδ : 0 < δ := half_pos hω
  have hβ : β < σ := sub_lt_self _ (by linarith only [mul_pos hω hd])
  have hg : β+d < q-1 := by unfold d; linarith only [hβ,hσ]
  have hj : τ < β + (ω-δ)*d := by
    unfold β δ τ
    linarith only [mul_pos hω hd]
  obtain ⟨D,hD,hreg⟩ := windows β hβ
  obtain ⟨_,C⟩ := exists_control (p := p) hD hq hδ hd hg
  obtain ⟨c,hc,N,hgain⟩ := C.uniform hj
  obtain ⟨n,hn⟩ := whole (σ-c/2) (sub_lt_self _ (half_pos hc))
  have h8 : 0 < ω*d/8 := by positivity
  refine ⟨min (ω*d/8) (c/2), lt_min h8 (half_pos hc), max D (max N n), ?_⟩
  intro m hm a b hA ha hb hcap u v
  rw [affine_moment]
  let B := b ∘ (Units.mulLeft u).symm
  have hB : Law B := ⟨fun _ => hb.nonneg _,(Equiv.sum_comp _ b).trans hb.total⟩
  have hp := log_prime_pos p
  have he (x y : ℝ) (h : x ≤ y) : -y * m * log p ≤ -x * m * log p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg h)
      (Nat.cast_nonneg _)) hp.le
  have hz := moment_pos ha q
  have hw := moment_pos (ha.convolve hB) q
  obtain ⟨hmD,hm'⟩ := max_le_iff.mp hm
  obtain ⟨hmN,hmn⟩ := max_le_iff.mp hm'
  rcases le_total (log (moment q a)) (-τ*m*log p) with h | h
  · have hmon := gibbs_nonneg ha hB hq
    rw [Real.log_div hz.ne' hw.ne'] at hmon
    exact ((sub_nonneg.mp hmon).trans h).trans
      (he _ τ (add_le_add_right (min_le_left _ _) σ))
  · have h1 := hgain m hmN a B ha hB (hreg m hmD a hA) h (fun _ => hcap _)
    have h2 := Real.log_le_log hw h1
    have hp' := prime_real_pos p
    rw [Real.log_mul (rpow_pos_of_pos hp' _).ne' hz.ne', Real.log_rpow hp'] at h2
    apply le_trans _ (he _ (σ+c/2) (add_le_add_right (min_le_right _ _) σ))
    linarith only [h2,hn m hmn a hA]
end Ternary.ModBlock
end
-- Ternary.Correction
noncomputable section
namespace Ternary.Clock
private theorem expand_four (e : ℕ) : ∃ k, 4 ^ e = 1 + 3 * k := by
  induction e with
  | zero => exact ⟨0,rfl⟩
  | succ e ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨1 + 4 * k,?_⟩
    rw [pow_succ,h]
    ring
private theorem mod_nine {e : ℕ} (h : 4 ^ e ≡ 1 [MOD 9]) : 3 ∣ e := by
  have h' := (show 4 ^ 3 ≡ 1 [MOD 9] by decide).pow (e / 3)
  rw [← pow_mul, one_pow] at h'
  have he : 4 ^ (e % 3) ≡ 1 [MOD 9] := by
    have ht := h'.mul_left (4 ^ (e % 3))
    rw [← pow_add, Nat.mod_add_div, mul_one] at ht
    exact ht.symm.trans h
  rcases show e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 by omega with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1] at he
    exact False.elim ((by decide : ¬ 4 ^ 1 ≡ 1 [MOD 9]) he)
  · rw [h2] at he
    exact False.elim ((by decide : ¬ 4 ^ 2 ≡ 1 [MOD 9]) he)
private theorem step (L u : ℕ) :
    4 ^ (3 * u) ≡ 1 [MOD 3 ^ (L + 2)] ↔ 4 ^ u ≡ 1 [MOD 3 ^ (L + 1)] := by
  obtain ⟨k,hk⟩ := expand_four u
  have hc : Nat.Coprime (3 ^ (L + 1)) (1 + 3 * k + 3 * k ^ 2) := by
    apply Nat.Coprime.pow_left
    rw [show 1 + 3 * k + 3 * k ^ 2 = (k + k ^ 2) * 3 + 1 by ring]
    simp
  have eq : 4 ^ (3 * u) = 1 + 3 * (3 * k * (1 + 3 * k + 3 * k ^ 2)) := by
    rw [mul_comm 3 u, pow_mul, hk]
    ring
  rw [eq, hk, Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left,
    Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left, pow_succ' 3 (L+1),
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
  exact ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
theorem order_four (L e : ℕ) :
    4 ^ e ≡ 1 [MOD 3 ^ (L + 1)] ↔ 3 ^ L ∣ e := by
  induction L generalizing e with
  | zero =>
    obtain ⟨k,hk⟩ := expand_four e
    simp [hk, Nat.ModEq]
  | succ L ih =>
    constructor
    · intro h
      have h9 := h.of_dvd (show 9 ∣ 3 ^ (L + 2) from pow_dvd_pow 3 (by omega : 2 ≤ L + 2))
      obtain ⟨u,rfl⟩ := mod_nine h9
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
      exact (ih u).mp ((step L u).mp h)
    · intro h
      obtain ⟨u,rfl⟩ := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero L)) h
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)] at h
      exact (step L u).mpr ((ih u).mpr h)
theorem same_multiplier (L c : ℕ) :
    2 ^ (c + 2 * 3 ^ L) ≡ 2 ^ c [MOD 3 ^ (L + 1)] := by
  rw [pow_add 2 c, pow_mul 2, show 2 ^ 2 = (4 : ℕ) from rfl]
  simpa only [mul_one] using ((order_four L (3 ^ L)).mpr (dvd_refl _)).mul_left (2 ^ c)
def delta (L : ℕ) (u : Fin (3 ^ L)) : Fin (3 ^ L) :=
  ⟨((4 ^ (3 ^ L - u.val) - 1) / 3) % 3 ^ L, Nat.mod_lt _ (by positivity)⟩
theorem delta_spec (L : ℕ) (u : Fin (3 ^ L)) :
    4 ^ u.val * (1 + 3 * (delta L u).val) ≡ 1 [MOD 3 ^ (L + 1)] := by
  obtain ⟨k,hk⟩ := expand_four (3 ^ L - u.val)
  have hv : (delta L u).val ≡ k [MOD 3 ^ L] := by
    simp [delta,hk,Nat.ModEq]
  have h := ((hv.mul_left' 3).add_left 1).mul_left (4 ^ u.val)
  rw [← hk, ← pow_add, Nat.add_sub_of_le u.isLt.le, ← pow_succ'] at h
  exact h.trans ((order_four L _).mpr (dvd_refl _))
private theorem eq_of_le {L : ℕ} {i j : Fin (3 ^ L)} (hle : i ≤ j)
    (h : delta L i = delta L j) : i = j := by
  have hi := (delta_spec L i).mul_left (4 ^ (j.val - i.val))
  rw [h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_one] at hi
  have hd := (order_four L _).mp (hi.symm.trans (delta_spec L j))
  have hl : j.val - i.val < 3 ^ L := (Nat.sub_le _ _).trans_lt j.isLt
  have hh : j.val - i.val = 0 := by
    by_contra hn
    exact hl.not_ge (Nat.le_of_dvd (by omega) hd)
  exact Fin.ext (by change i.val ≤ j.val at hle; omega)
theorem delta_bijective (L : ℕ) : Function.Bijective (delta L) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j h
  rcases le_total i j with h' | h'
  · exact eq_of_le h' h
  · exact (eq_of_le h' h.symm).symm
end Ternary.Clock
end
-- Ternary.Growth
noncomputable section
namespace Ternary.Shortcut
open Finset Filter
open scoped Topology
namespace Growth
theorem absorb_polynomial (k : ℕ) (C : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^k * x^n < y^n := by
  have hy := hx.trans_lt hxy
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hx hy.le) ((div_lt_one hy).mpr hxy)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * ((n : ℝ)^k * (x/y)^n) < 1 at hn
  rwa [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (pow_pos hy n), ← mul_assoc] at hn
end Growth
end Ternary.Shortcut
end
-- Ternary.Rows
noncomputable section
namespace Ternary.Syracuse.Rows
open Finset Real
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {a : X → ℝ} {q : ℝ}
def row (a : X → ℝ) (f : X → Y) (y : Y) (x : X) : ℝ :=
  if 0 < push f a y then (if f x = y then a x else 0) / push f a y else a x
omit [Fintype Y] in
theorem row_law (ha : Law a) (f : X → Y) (y : Y) : Law (row a f y) := by
  by_cases h : 0 < push f a y
  · constructor
    · intro x
      simp only [row,h,ite_true]
      apply div_nonneg _ h.le
      split
      · exact ha.nonneg _
      · exact le_rfl
    · simp only [row, h, ite_true, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ h.ne'
  · have he : row a f y = a := funext (fun _ => by simp [row,h])
    exact he.symm ▸ ha
theorem row_mul (ha : Law a) (f : X → Y) (y : Y) (x : X) :
    push f a y * row a f y x = if f x = y then a x else 0 := by
  rcases ((ha.push f).nonneg y).eq_or_lt with h | h
  · rw [← h, zero_mul]
    split
    next hx =>
      rcases (ha.nonneg x).eq_or_lt with hx0 | hx0
      · exact hx0
      · exact False.elim (((push_pos_iff ha f y).mpr ⟨x,hx,hx0⟩).ne h)
    next => rfl
  · simp only [row,h,ite_true,mul_div_cancel₀ _ h.ne']
omit [Fintype Y] in
theorem row_support (f : X → Y) (y : Y) (h : 0 < push f a y) {x : X}
    (hx : 0 < row a f y x) : f x = y := by
  by_contra hn
  simp [row, h, hn] at hx
private theorem power_split {x : ℝ} (hx : 0 ≤ x) (hq : 1 < q) :
    x ^ q = x * x^(q-1) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
  rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
theorem moment_injective_support (ha : Law a) (hq : 1 < q) (g : X → Z)
    (hinj : ∀ x x', 0 < a x → 0 < a x' → g x = g x' → x = x') :
    moment q (push g a) = moment q a := by
  have he (x : X) (hx : 0 < a x) : push g a (g x) = a x := by
    unfold push
    rw [sum_eq_single x]
    · simp
    · intro u _ hu
      split
      next h =>
        exact (ha.nonneg u).eq_or_lt.elim Eq.symm
          (fun hp => False.elim (hu (hinj u x hp hx h)))
      next => rfl
    · simp
  have ht : moment q (push g a) =
      ∑ z, push g a z * (push g a z)^(q-1) :=
    sum_congr rfl (fun z _ => power_split ((ha.push g).nonneg z) hq)
  rw [ht, push_sum g a (fun z => (push g a z)^(q-1))]
  apply sum_congr rfl
  intro x _
  rw [power_split (ha.nonneg x) hq]
  rcases (ha.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · rw [he x h]
theorem row_charge (ha : Law a) (hq : 1 < q) (f : X → Y) (g : X → Z) (y : Y)
    (hinj : ∀ x x', f x = y → f x' = y → g x = g x' → x = x') :
    (push f a y)^q * moment q (push g (row a f y)) ≤ push f (fun x => a x ^ q) y := by
  rcases ((ha.push f).nonneg y).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
    apply sum_nonneg
    intro x _
    split
    · exact rpow_nonneg (ha.nonneg _) _
    · exact le_rfl
  have hr := row_law ha f y
  have hi (x x' : X) (hx : 0 < row a f y x) (hx' : 0 < row a f y x') :
      g x = g x' → x = x' :=
    hinj x x' (row_support f y h hx) (row_support f y h hx')
  rw [moment_injective_support hr hq g hi, moment, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← Real.mul_rpow h.le (hr.nonneg _), row_mul ha]
  split <;> simp [Real.zero_rpow (by linarith : q ≠ 0)]
section
variable {G : Type*} [Fintype G] [CommRing G] {b : G → ℝ}
    (u : X → Gˣ) (r : X → G)
def mix (a : X → ℝ) (b : G → ℝ) (z : G) : ℝ :=
  ∑ x, a x * b ((u x).val * (z-r x))
theorem mix_law (ha : Law a) (hb : Law b) : Law (mix u r a b) where
  nonneg _ := sum_nonneg fun x _ => mul_nonneg (ha.nonneg x) (hb.nonneg _)
  total := by
    unfold mix
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans ha.total
    intro x _
    rw [← mul_sum]
    have he : ∑ z, b ((u x).val * (z-r x)) = 1 := by
      simp only [sub_eq_add_neg]
      exact (Equiv.sum_comp ((Equiv.addRight (-r x)).trans (Units.mulLeft (u x))) b).trans
        hb.total
    rw [he, mul_one]
theorem mix_moment (ha : Law a) (hb : Law b) (hq : 1 < q) :
    moment q (mix u r a b) ≤ moment q b := by
  unfold moment mix
  simp only [sub_eq_add_neg]
  exact mixture_of_permutations hb hq ha
    (fun x => (Equiv.addRight (-r x)).trans (Units.mulLeft (u x)))
theorem mix_convolution [DecidableEq G] (ha : Law a) (b : G → ℝ)
    (v : Gˣ) (hv : ∀ x, 0 < a x → u x = v) :
    mix u r a b = convolve (fun z => b (v.val*z)) (push r a) := by
  funext z
  have h := push_sum r a (fun t => b (v.val*(z-t)))
  unfold mix convolve left shear independent
  have he : ∑ x, a x * b ((u x).val * (z-r x)) = ∑ x, a x * b (v.val*(z-r x)) := by
    apply sum_congr rfl
    intro x _
    rcases (ha.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [hv x h]
  rw [he, ← h]
  exact sum_congr rfl (by intro i _; exact mul_comm _ _)
variable {J : Type*} [Fintype J] [DecidableEq J]
omit [Fintype G] in
theorem recombine (ha : Law a) (f : X → Y) (label : X → J) (b : G → ℝ)
    (y : Y) (z : G) :
    (∑ j, push (pair f label) a (y,j) *
      mix u r (row a (pair f label) (y,j)) b z) =
    ∑ x, a x * (if f x = y then b ((u x).val * (z-r x)) else 0) := by
  simp only [mix, mul_sum, ← mul_assoc, row_mul ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : f x = y <;> simp [pair, h, ite_mul]
end
variable {J : Type*} [Fintype J] [DecidableEq J]
def cost (a : X → ℝ) (f : X → Y) (label : X → J) (g : X → Z)
    (tail : J) (q : ℝ) (y : Y) (i : J) : ℝ :=
  if i = tail ∨ push (pair f label) a (y,i) = 0 then 1
  else moment q (push g (row a (pair f label) (y,i)))
theorem total_charge (ha : Law a) (hq : 1 < q) (f : X → Y) (label : X → J)
    (g : X → Z) (tail : J)
    (hs : ∀ y i, i ≠ tail → ∀ x x',
      pair f label x = (y,i) → pair f label x' = (y,i) → g x = g x' → x = x') :
    (∑ y, ∑ i, (push (pair f label) a (y,i))^q * cost a f label g tail q y i) ≤
      moment q a + (push label a tail)^q := by
  let P := pair f label
  let w := push P a
  let A := push P (fun x => a x^q)
  have hw : Law w := ha.push _
  have hA (s) : 0 ≤ A s := by
    apply sum_nonneg
    intro x _
    split
    · exact rpow_nonneg (ha.nonneg _) _
    · exact le_rfl
  have hpt (y : Y) (i : J) :
      w (y,i)^q * cost a f label g tail q y i ≤ A (y,i) +
      if i = tail then w (y,i)^q else 0 := by
    unfold cost
    by_cases hi : i = tail
    · simp only [hi, true_or, ite_true, mul_one]
      exact le_add_of_nonneg_left (hA _)
    have hi' : ¬i = tail := hi
    simp only [hi',false_or,ite_false,add_zero]
    split
    next hw0 =>
      change w (y,i) = 0 at hw0
      rw [hw0, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
      exact hA _
    next => exact row_charge ha hq _ g _ (hs y i hi)
  have hsum : ∑ y, ∑ i, A (y,i) = moment q a := by
    rw [← Fintype.sum_prod_type]
    simpa only [mul_one,A,moment] using push_sum P (fun x => a x^q) (fun _ => 1)
  have ht : ∑ y, w (y,tail)^q ≤ (push label a tail)^q := by
    have he : ∑ y, w (y,tail) = push label a tail := congrFun (right_push f label a) tail
    rw [← he]
    exact moment_le_mass (w := fun y => w (y,tail)) (fun y => hw.nonneg _) hq
  have htot := sum_le_sum (s := univ) (fun y _ =>
    sum_le_sum (s := univ) (fun i _ => hpt y i))
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hsum] at htot
  exact htot.trans (add_le_add le_rfl ht)
end Ternary.Syracuse.Rows
end
-- Ternary.GeometricGrouping
noncomputable section
namespace Ternary.Syracuse.Geometric
open Finset Filter Real
open scoped Topology
variable {K n m : ℕ} {q : ℝ}
open Ternary.ModBlock Ternary.Words Ternary.Syracuse.Rows
def tail (n : ℕ) : Fin (20*n+2) := ⟨20*n+1, by omega⟩
def tag (v : Fin n → Fin K) : Fin (20*n+2) :=
  ⟨min (letters v).sum (20*n+1), by omega⟩
theorem tag_tail (v : Fin n → Fin K) :
    tag v = tail n ↔ 20*n < (letters v).sum := by
  rw [Fin.ext_iff]
  simp only [tag,tail]
  omega
theorem short_tag {v : Fin n → Fin K} {i : Fin (20*n+2)}
    (h : tag v = i) (hi : i ≠ tail n) : (letters v).sum = i.val ∧ (letters v).sum ≤ 20*n := by
  subst i
  rw [ne_eq,tag_tail] at hi
  simp only [tag]
  omega
def slope (m : ℕ) (v : Fin n → Fin K) : (ZMod (3^m))ˣ :=
  (unit_two m (letters v).sum).unit
theorem separated_row (y : ZMod (3^n)) (i : Fin (20*n+2)) (hi : i ≠ tail n)
    (u v : Fin n → Fin K)
    (hu : pair ((model K).code n) tag u = (y,i))
    (hv : pair ((model K).code n) tag v = (y,i))
    (hr : (model K).offset n (20*n) u = (model K).offset n (20*n) v) : u = v := by
  have hlow : residue n (letters u) = residue n (letters v) :=
    congrArg Prod.fst (hu.trans hv.symm)
  obtain ⟨hs,hle⟩ := short_tag (v := u) (congrArg Prod.snd hu) hi
  obtain ⟨hs',_⟩ := short_tag (v := v) (congrArg Prod.snd hv) hi
  have hall : residue (n+20*n) (letters u) = residue (n+20*n) (letters v) := by
    rw [← ModBlock.low_self (residue _ (letters u)), ← ModBlock.low_self (residue _ (letters v)),
      ModBlock.low_split n (20*n)]
    refine ⟨?_,hr⟩
    change (↑(Words.low (n+20*n) (letters u)) : ZMod (3^n)) =
      ↑(Words.low (n+20*n) (letters v))
    rw [split_low, split_low n (20*n) (letters v), Words.low, Words.low, hlow]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  exact letters_injective (separation (K := 20) (valid_letters u) (valid_letters v)
    (by simp) (hs.trans hs'.symm) (by simpa using hle) (by simp; omega) hall)
end Ternary.Syracuse.Geometric
end
-- Ternary.GeometricCount
noncomputable section
namespace Ternary.Shortcut
open Finset Filter Real
open Ternary.Words Ternary.Syracuse
open scoped Topology
variable {K k n t : ℕ}
theorem letters_cover {w : List ℕ} (hv : Valid w) (hs : w.sum ≤ K) (hn : w.length = n) :
    ∃ v : Fin n → Fin K, letters v = w := by
  have hlen : w.reverse.length = n := by simp [hn]
  let idx := fun i : Fin n => Fin.cast hlen.symm i
  let e := fun i : Fin n => w.reverse.get (idx i)
  have he (i : Fin n) : e i ∈ w :=
    List.mem_reverse.mp (w.reverse.get_mem (idx i))
  have hpos (i : Fin n) : 0 < e i := hv _ (he i)
  have hle (i : Fin n) : e i ≤ K := (List.le_sum_of_mem (he i)).trans hs
  let v := fun i : Fin n => (⟨e i - 1, by have := hpos i; have := hle i; omega⟩ : Fin K)
  have he' (i : Fin n) : (v i).val + 1 = e i := Nat.sub_add_cancel (hpos i)
  refine ⟨v,?_⟩
  have hlist : List.ofFn e = w.reverse := by
    apply List.ext_getElem (by simp [hn])
    intro j hj hj'
    rw [List.getElem_ofFn]
    rfl
  simp only [letters, he', hlist, List.reverse_reverse]
end Ternary.Shortcut
end
-- Ternary.Results
noncomputable section
namespace Ternary
open Filter
open scoped Topology
namespace IntegerTree
theorem full_set (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t} = (pre k t : Set ℤ) := by
  ext x
  exact mem_pre.symm
theorem pruned_set (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t ∧ ¬3 ∣ x} = (pruned k t : Set ℤ) := by
  ext x
  exact mem_pruned.symm
theorem finite_fibres (k : ℕ) (t : ℤ) :
    {x : ℤ | T^[k] x = t}.Finite ∧ {x : ℤ | T^[k] x = t ∧ ¬3 ∣ x}.Finite := by
  rw [full_set,pruned_set]
  exact ⟨Finset.finite_toSet _,Finset.finite_toSet _⟩
end IntegerTree
end Ternary
end
-- Ternary.Statement
noncomputable section
namespace ApplegateLagarias
open Filter
open scoped Topology
def T (x : ℤ) : ℤ := if Even x then x/2 else (3*x+1)/2
theorem step_eq : T = Ternary.IntegerTree.T := by
  funext x
  simp only [T,Int.even_iff,Ternary.IntegerTree.T]
theorem finite (k : ℕ) (a : ℤ) :
    {x : ℤ | T^[k] x = a}.Finite ∧ {x : ℤ | T^[k] x = a ∧ ¬3 ∣ x}.Finite := by
  rw [step_eq]
  exact Ternary.IntegerTree.finite_fibres k a
end ApplegateLagarias
end
-- Ternary.CriticalOperators
noncomputable section
namespace Ternary.Critical
open Filter Finset
open scoped Topology
abbrev Target := {t : ℤ // ¬ (3 : ℤ) ∣ t}
def double (t : Target) : Target :=
  ⟨2*t.val, by have := t.property; omega⟩
theorem double_iterate (t : Target) (j : ℕ) :
    (double^[j] t).val = 2^j*t.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change 2 * (double^[j] t).val = _
    rw [ih, pow_succ', mul_assoc]
variable {a b : ℝ} {h : Weight}
end Ternary.Critical
end
-- Ternary.ExtremeFinite
noncomputable section
namespace Ternary.Critical
open Finset Filter
open scoped Topology
def cycleLen (n : ℕ) := 2 * 3^n
end Ternary.Critical
end
-- Ternary.LocalBounds
noncomputable section
namespace Ternary.Critical
open Filter
private theorem double_to_one (p : ℕ) (t : Target) :
    ∃ e ≤ cycleLen p, (2:ℤ)^e * t.val ≡ 1 [ZMOD (3:ℤ)^(p+1)] := by
  have ht := t.property
  obtain ⟨i,hi,hi'⟩ : ∃ i ≤ 1, ((2:ℤ)^i*t.val) % 3 = 1 := by
    by_cases h : t.val % 3 = 1
    · exact ⟨0,by decide,by simpa using h⟩
    · exact ⟨1,by decide,by rw [pow_one]; omega⟩
  let z := ((2:ℤ)^i*t.val) / 3
  have he : (2:ℤ)^i*t.val = 1+3*z := by unfold z; omega
  let v := z % (3:ℤ)^p
  have hv : 0 ≤ v := Int.emod_nonneg _ (by positivity)
  have hv' : v.toNat < 3^p := by
    have h : (v.toNat : ℤ) < (3:ℤ)^p := by
      rw [Int.toNat_of_nonneg hv]
      exact Int.emod_lt_of_pos _ (by positivity)
    exact_mod_cast h
  obtain ⟨a,ha⟩ := (Clock.delta_bijective p).surjective ⟨v.toNat,hv'⟩
  have hd : z ≡ (↑(Clock.delta p a).val : ℤ) [ZMOD (3:ℤ)^p] := by
    rw [ha]
    change z ≡ (v.toNat : ℤ) [ZMOD (3:ℤ)^p]
    rw [Int.toNat_of_nonneg hv]
    exact (Int.mod_modEq _ _).symm
  have hu : (4:ℤ)^a.val * (1+3*(Clock.delta p a).val) ≡ 1 [ZMOD (3:ℤ)^(p+1)] := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      Int.natCast_modEq_iff.mpr (Clock.delta_spec p a)
  have hz := (hd.mul_left' (c := 3)).add_left 1
  rw [← pow_succ'] at hz
  refine ⟨2*a.val+i,by unfold cycleLen; omega,?_⟩
  rw [pow_add (2:ℤ),mul_assoc,he,pow_mul (2:ℤ),show (2:ℤ)^2 = 4 by decide]
  exact (hz.mul_left _).trans hu
theorem bounded_doubling (p : ℕ) (t u : Target) :
    ∃ e ≤ 4*3^p, (double^[e] t).val ≡ u.val [ZMOD (3:ℤ)^p] := by
  obtain ⟨i,hi,ht⟩ := double_to_one p t
  obtain ⟨j,hj,hu⟩ := double_to_one p u
  have hc : (2:ℤ)^cycleLen p ≡ 1 [ZMOD (3:ℤ)^(p+1)] := by
    simpa [cycleLen] using Int.natCast_modEq_iff.mpr (Clock.same_multiplier p 0)
  have hx := hu.mul_left (2^(cycleLen p-j))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj] at hx
  have hr := ((ht.mul_left (2^(cycleLen p-j))).trans hx.symm).trans (hc.mul_right _)
  rw [one_mul,← mul_assoc,← pow_add] at hr
  refine ⟨cycleLen p-j+i,by unfold cycleLen at *; omega,?_⟩
  rw [double_iterate]
  exact hr.of_dvd (pow_dvd_pow _ (by omega))
variable {p n : ℕ} {u : Target} {a b : ℝ}
end Ternary.Critical
end
-- BridgeWords
noncomputable section
namespace MathFind.Bridge
abbrev Word := List Bool
def ones : Word → ℕ
  | [] => 0
  | false :: u => ones u
  | true :: u => ones u + 1
def numerator : Word → ℤ
  | [] => 0
  | false :: u => numerator u
  | true :: u => 2^u.length + 3*numerator u
def hit (j : ℕ) (x : ℤ) (u : Word) : Prop :=
  (3:ℤ)^j ∣ 2^u.length*x - numerator u
instance (j : ℕ) (x : ℤ) (u : Word) : Decidable (hit j x u) := by
  unfold hit
  infer_instance
@[simp] theorem hit_zero (x : ℤ) (u : Word) : hit 0 x u := by
  simp [hit]
theorem hit_false (j : ℕ) (x : ℤ) (u : Word) :
    hit j x (false :: u) ↔ hit j (2*x) u := by
  simp only [hit, List.length_cons, numerator, pow_succ, mul_assoc]
theorem cancel_two (a : ℤ) (k : ℕ) : (3:ℤ) ∣ 2^k*a ↔ (3:ℤ) ∣ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    omega
theorem hit_true (j : ℕ) (x : ℤ) (u : Word) :
    hit (j+1) x (true :: u) ↔ 3 ∣ 2*x-1 ∧ hit j ((2*x-1)/3) u := by
  have he : 2^(true :: u).length*x - numerator (true :: u) =
      2^u.length*(2*x-1) - 3*numerator u := by
    rw [List.length_cons, numerator, pow_succ]
    ring
  have hf (h : 3 ∣ 2*x-1) :
      2^u.length*(2*x-1) - 3*numerator u =
      3*(2^u.length*((2*x-1)/3)-numerator u) := by
    have h3 : 3*((2*x-1)/3) = 2*x-1 := by omega
    calc
      _ = 2^u.length*(3*((2*x-1)/3)) - 3*numerator u := by rw [h3]
      _ = _ := by ring
  unfold hit
  rw [he,pow_succ']
  constructor
  · intro h
    have hd : 3 ∣ 2^u.length*(2*x-1) - 3*numerator u :=
      dvd_trans (dvd_mul_right _ _) h
    have ha : 3 ∣ 2*x-1 := (cancel_two _ u.length).mp (by omega)
    rw [hf ha] at h
    exact ⟨ha,Int.dvd_of_mul_dvd_mul_left (by decide : (3:ℤ) ≠ 0) h⟩
  · rintro ⟨ha,h⟩
    rw [hf ha]
    exact mul_dvd_mul_left _ h
theorem hit_append (j : ℕ) (x : ℤ) (u v : Word) (h : j ≤ ones u) :
    hit j x (u ++ v) ↔ hit j x u := by
  induction u generalizing j x with
  | nil =>
    have : j = 0 := by simp [ones] at h; omega
    simp [this]
  | cons a u ih =>
    cases a with
    | false =>
      rw [List.cons_append,hit_false,hit_false]
      exact ih j (2*x) h
    | true =>
      cases j with
      | zero => simp
      | succ j =>
        rw [List.cons_append,hit_true,hit_true]
        exact and_congr_right (fun _ => ih j _ (by simp only [ones] at h; omega))
theorem ones_append (u v : Word) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b u ih => cases b <;> simp [ones,ih,Nat.add_right_comm]
def score (j : ℕ) (x : ℤ) (u : Word) : ℝ :=
  if j < ones u then
    (if hit (j+1) x u then (3:ℝ)^(j+1) else 0) -
    (if hit j x u then (3:ℝ)^j else 0)
  else 0
theorem score_append (j : ℕ) (x : ℤ) (u v : Word) (h : j < ones u) :
    score j x (u ++ v) = score j x u := by
  have hl : j < ones (u ++ v) := by rw [ones_append]; omega
  simp only [score,if_pos h,if_pos hl,hit_append (j+1) x u v h,hit_append j x u v h.le]
end MathFind.Bridge
end
-- GapInsertion
noncomputable section
namespace Ternary.Cover
open Real
abbrev Plan := List (ℕ × ℕ)
def Legal (ok : ℕ → ℕ → Prop) (H : ℕ) : ℕ → ℕ → Plan → Prop
  | a, b, [] => a ≤ b
  | a, b, (l,r) :: xs =>
    a ≤ l ∧ l < r ∧ H ≤ r - l ∧ ok l r ∧ Legal ok H r b xs
def covered : Plan → ℕ
  | [] => 0
  | (l,r) :: xs => r - l + covered xs
def stop : ℕ → Plan → ℕ
  | a, [] => a
  | _, (_,r) :: xs => stop r xs
def price (seg gap : ℕ → ℝ) : ℕ → Plan → ℝ
  | _, [] => 0
  | a, (l,r) :: xs => gap (l-a) + seg (r-l) + price seg gap r xs
def gaps : ℕ → ℕ → Plan → Plan
  | a, b, [] => [(a,b)]
  | a, b, (l,r) :: xs => (a,l) :: gaps r b xs
def insertAll (f : ℕ → ℕ → Plan) : ℕ → ℕ → Plan → Plan
  | a, b, [] => f a b
  | a, b, (l,r) :: xs => f a l ++ (l,r) :: insertAll f r b xs
variable {ok : ℕ → ℕ → Prop} {a b c H H' : ℕ} {xs ys : Plan}
  {seg gap : ℕ → ℝ} {ε : ℝ}
theorem legal_bounds (h : Legal ok H a b xs) :
    a ≤ stop a xs ∧ stop a xs ≤ b ∧ covered xs ≤ b - a := by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl, h, Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, _, _, ht⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := ih ht
    rw [stop, covered]
    omega
theorem legal_mono (h : Legal ok H' a b xs) (hh : H ≤ H') (hbc : b ≤ c) :
    Legal ok H a c xs := by
  induction xs generalizing a with
  | nil => exact le_trans (show a ≤ b from h) hbc
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, hlen, hok, ht⟩ := h
    exact ⟨hal, hlr, hh.trans hlen, hok, ih ht⟩
theorem legal_append (hu : Legal ok H a b xs) (hv : Legal ok H b c ys) :
    Legal ok H a c (xs ++ ys) := by
  induction xs generalizing a with
  | nil =>
    have hab : a ≤ b := hu
    cases ys with
    | nil => exact hab.trans (show b ≤ c from hv)
    | cons y ys =>
      obtain ⟨l,r⟩ := y
      obtain ⟨h, ht⟩ := hv
      exact ⟨hab.trans h, ht⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, hlen, hok, ht⟩ := hu
    exact ⟨hal, hlr, hlen, hok, ih ht⟩
theorem covered_append (xs ys : Plan) : covered (xs ++ ys) = covered xs + covered ys := by
  induction xs with
  | nil => simp [covered]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    simp only [List.cons_append, covered, ih, add_assoc]
theorem price_append (seg gap : ℕ → ℝ) (a : ℕ) (xs ys : Plan) :
    price seg gap a (xs ++ ys) = price seg gap a xs + price seg gap (stop a xs) ys := by
  induction xs generalizing a with
  | nil => simp [stop, price]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    simp only [List.cons_append, price, stop, ih, add_assoc]
theorem gaps_ordered (h : Legal ok H a b xs) : ∀ g ∈ gaps a b xs, g.1 ≤ g.2 := by
  induction xs generalizing a with
  | nil => simpa [gaps] using (show a ≤ b from h)
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, _, _, _, ht⟩ := h
    simpa [gaps] using And.intro hal (ih ht)
theorem insertion (hg : Monotone gap) (h : Legal ok H a b xs) (f : ℕ → ℕ → Plan)
    (hf : ∀ g ∈ gaps a b xs, Legal ok H g.1 g.2 (f g.1 g.2)) :
    Legal ok H a b (insertAll f a b xs) ∧
    covered (insertAll f a b xs) =
      covered xs + ((gaps a b xs).map fun g => covered (f g.1 g.2)).sum ∧
    price seg gap a (insertAll f a b xs) ≤ price seg gap a xs +
      ((gaps a b xs).map fun g => price seg gap g.1 (f g.1 g.2)).sum := by
  induction xs generalizing a with
  | nil =>
    have h₀ := hf (a,b) (by simp [gaps])
    simpa [insertAll, covered, price, gaps] using h₀
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, hlen, hok, ht⟩ := h
    have h₀ : Legal ok H a l (f a l) := hf (a,l) (by simp [gaps])
    obtain ⟨h₁, h₂, h₃⟩ := ih ht (fun g hmem => hf g (List.mem_cons_of_mem _ hmem))
    rw [insertAll]
    refine ⟨legal_append h₀ (show Legal ok H l b ((l,r) :: insertAll f r b xs)
      from ⟨le_rfl, hlr, hlen, hok, h₁⟩), ?_, ?_⟩
    · simp only [covered_append, covered, h₂, gaps, List.map_cons, List.sum_cons]
      omega
    · have hgap := hg (Nat.sub_le_sub_left (legal_bounds h₀).1 l)
      simp only [price_append, price, gaps, List.map_cons, List.sum_cons]
      linarith
def Allowed (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ) (H a b : ℕ) (xs : Plan) :
    Prop := Legal ok H a b xs ∧ price seg gap a xs ≤ ε * covered xs
theorem local_prices (f : ℕ → ℕ → Plan) (gs : Plan)
    (hf : ∀ g ∈ gs, Allowed ok seg gap ε H g.1 g.2 (f g.1 g.2)) :
    (gs.map fun g => price seg gap g.1 (f g.1 g.2)).sum ≤
      ε * (↑((gs.map fun g => covered (f g.1 g.2)).sum) : ℝ) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (hf g List.mem_cons_self).2 (ih fun z hz => hf z (List.mem_cons_of_mem _ hz))
theorem insertion_budget (hg : Monotone gap) (hh : H ≤ H')
    (h : Allowed ok seg gap ε H' a b xs) (f : ℕ → ℕ → Plan)
    (hf : ∀ g ∈ gaps a b xs, Allowed ok seg gap ε H g.1 g.2 (f g.1 g.2)) :
    Allowed ok seg gap ε H a b (insertAll f a b xs) ∧
    covered (insertAll f a b xs) =
      covered xs + ((gaps a b xs).map fun g => covered (f g.1 g.2)).sum := by
  obtain ⟨hv, he, hp⟩ := insertion (seg := seg) hg (legal_mono h.1 hh le_rfl) f
    (fun g hs => (hf g hs).1)
  refine ⟨⟨hv, hp.trans ?_⟩, he⟩
  rw [he, Nat.cast_add, mul_add]
  exact add_le_add h.2 (local_prices f _ hf)
def best (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ) (H a b : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => ∃ xs, Allowed ok seg gap ε H a b xs ∧ covered xs = n) (b-a)
theorem best_attained (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ) (H : ℕ)
    (hab : a ≤ b) : ∃ xs, Allowed ok seg gap ε H a b xs ∧
      covered xs = best ok seg gap ε H a b := by
  classical
  unfold best
  exact Nat.findGreatest_spec
    (P := fun n => ∃ xs, Allowed ok seg gap ε H a b xs ∧ covered xs = n)
    (Nat.zero_le _) ⟨[], ⟨hab, by simp [price, covered]⟩, rfl⟩
theorem le_best (h : Allowed ok seg gap ε H a b xs) :
    covered xs ≤ best ok seg gap ε H a b := by
  classical
  unfold best
  exact Nat.le_findGreatest (legal_bounds h.1).2.2 ⟨xs, h, rfl⟩
theorem best_mono (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ)
    (hh : H ≤ H') (hab : a ≤ b) (hbc : b ≤ c) :
    best ok seg gap ε H' a b ≤ best ok seg gap ε H a c := by
  obtain ⟨xs, h, he⟩ := best_attained ok seg gap ε H' hab
  rw [← he]
  exact le_best ⟨legal_mono h.1 hh hbc, h.2⟩
theorem best_insertion (hg : Monotone gap) (hh : H ≤ H')
    (h : Allowed ok seg gap ε H' a b xs) :
    covered xs + ((gaps a b xs).map fun g => best ok seg gap ε H g.1 g.2).sum ≤
      best ok seg gap ε H a b := by
  classical
  let f := fun l r : ℕ => if h : l ≤ r then (best_attained ok seg gap ε H h).choose else []
  have hf : ∀ g ∈ gaps a b xs, Allowed ok seg gap ε H g.1 g.2 (f g.1 g.2) ∧
      covered (f g.1 g.2) = best ok seg gap ε H g.1 g.2 := by
    intro g hmem
    have hle := gaps_ordered h.1 g hmem
    dsimp only [f]
    rw [dif_pos hle]
    exact (best_attained ok seg gap ε H hle).choose_spec
  obtain ⟨hv, he⟩ := insertion_budget hg hh h f (fun g hm => (hf g hm).1)
  have heq : ((gaps a b xs).map fun g => covered (f g.1 g.2)) =
      (gaps a b xs).map fun g => best ok seg gap ε H g.1 g.2 :=
    List.map_congr_left fun g hm => (hf g hm).2
  rw [← heq, ← he]
  exact le_best hv
def logGap (g : ℕ) : ℝ := log (1 + (g : ℝ))
def logSegment (B : ℕ) : ℝ := 1 + log (1 + (B : ℝ))
theorem logGap_mono : Monotone logGap := by
  intro x y h
  exact log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr h) 1)
def S (ok : ℕ → ℕ → Prop) (ε : ℝ) (H a b : ℕ) : ℕ := best ok logSegment logGap ε H a b
theorem optimal_insertion (hh : H ≤ H') (h : Allowed ok logSegment logGap ε H' a b xs)
    (he : covered xs = S ok ε H' a b) :
    S ok ε H' a b + ((gaps a b xs).map fun g => S ok ε H g.1 g.2).sum ≤ S ok ε H a b := by
  rw [← he]
  exact best_insertion logGap_mono hh h
def high (d : ℕ) (R : ℕ → ℕ) (l r : ℕ) : Prop :=
  d ∣ l ∧ d ∣ r ∧ 13 * (r - l) ≤ 50 * (R r - R l)
theorem choose_length {δ σ c₀ : ℝ} (hd : 0 < δ) (hs : 0 < σ) (hc : 0 < c₀) (C : ℝ) :
    ∃ L : ℕ, 0 < L ∧ C + 1 < (c₀ / 2) * σ * (1 + δ) ^ L := by
  have h : 1 < 1 + δ := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((C + 1) / (c₀ / 2 * σ)) h
  have ht := (div_lt_iff₀ (by positivity : 0 < c₀ / 2 * σ)).mp
    (hj.trans_le (pow_le_pow_right₀ h.le (Nat.le_succ j)))
  exact ⟨j+1, Nat.succ_pos j, by rwa [mul_comm]⟩
theorem next_threshold {c₀ : ℝ} (hc : 0 < c₀) (K : ℝ) (H : ℕ) :
    ∃ J : ℕ, H < J ∧ log K / (J : ℝ) ≤ c₀ / 8 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (↑H : ℝ) (log K / (c₀ / 8)))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hJ
  refine ⟨J, Nat.cast_lt.mp h₁, ?_⟩
  have hp : (0 : ℝ) < J := (Nat.cast_nonneg H).trans_lt h₁
  rw [div_le_iff₀ hp, mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < c₀ / 8)).mp h₂).le
theorem thresholds {c₀ : ℝ} (hc : 0 < c₀) (K : ℕ → ℝ) (H₀ : ℕ) :
    ∃ h : ℕ → ℕ, h 0 = H₀ ∧ StrictMono h ∧
      ∀ i, log (K (h i)) / (h (i+1) : ℝ) ≤ c₀ / 8 := by
  let step := fun H => (next_threshold hc (K H) H).choose
  let h : ℕ → ℕ := Nat.rec H₀ (fun _ H => step H)
  have hstep : ∀ i, h i < h (i+1) ∧ log (K (h i)) / (h (i+1) : ℝ) ≤ c₀ / 8 :=
    fun i => (next_threshold hc (K (h i)) (h i)).choose_spec
  exact ⟨h, rfl, strictMono_nat_of_lt_succ (fun i => (hstep i).1), fun i => (hstep i).2⟩
def CloseAt (s : ℕ → ℝ) (δ u : ℝ) (L : ℕ) : Prop :=
  u ≤ s L ∧ ∃ i < L, s i ≤ (1 + δ) * s (i+1)
theorem strict_chain {s : ℕ → ℝ} {d : ℝ} (hd : 0 < d) {L : ℕ} (hL : 0 < L)
    (h : ∀ i < L, d * s (i+1) < s i) : d ^ L * s L < s 0 := by
  induction L with
  | zero => omega
  | succ j ih =>
    have ht := mul_lt_mul_of_pos_left (h j (Nat.lt_succ_self j)) (pow_pos hd j)
    rw [← mul_assoc, ← pow_succ] at ht
    by_cases hj : j = 0
    · subst j
      simpa only [pow_zero, one_mul] using ht
    · exact ht.trans (ih (by omega) (fun i hi => h i (by omega)))
theorem complement {s : ℕ → ℝ} {δ u v : ℝ} {L : ℕ} (hd : 0 ≤ δ) (hL : 0 < L)
    (hu : u ≤ v) (hv : v ≤ s L) (hne : ¬ CloseAt s δ u L) :
    (1 + δ) ^ L * v < s 0 := by
  have ht : ∀ i < L, (1 + δ) * s (i+1) < s i := fun i hi =>
    lt_of_not_ge fun h => hne ⟨hu.trans hv, i, hi, h⟩
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1 + δ) ^ L)).trans_lt
    (strict_chain (by positivity) hL ht)
theorem event_witness {h : ℕ → ℕ} (hh : Monotone h) (hab : a ≤ b)
    {δ u : ℝ} {L : ℕ}
    (he : CloseAt (fun i => (S ok ε (h i) a b : ℝ)) δ u L) :
    ∃ i < L, ∃ xs : Plan,
      Allowed ok logSegment logGap ε (h (i+1)) a b xs ∧
      covered xs = S ok ε (h (i+1)) a b ∧ u ≤ covered xs ∧
      (↑((gaps a b xs).map fun g => S ok ε (h i) g.1 g.2).sum : ℝ) ≤ δ * covered xs := by
  obtain ⟨hu, i, hi, hs⟩ := he
  obtain ⟨xs, hv, hmax⟩ := best_attained ok logSegment logGap ε (h (i+1)) hab
  have hx : covered xs = S ok ε (h (i+1)) a b := hmax
  refine ⟨i, hi, xs, hv, hx, ?_, ?_⟩
  · rw [hx]
    exact hu.trans (Nat.cast_le.mpr (best_mono ok logSegment logGap ε
      (hh (Nat.succ_le_of_lt hi)) hab le_rfl))
  · have hins := Nat.cast_le (α := ℝ) |>.mpr
      (optimal_insertion (hh (Nat.le_succ i)) hv hx)
    rw [Nat.cast_add] at hins
    rw [hx]
    dsimp only at hs
    linarith
theorem length_charge (h : Legal ok H a b xs) : xs.length * H ≤ covered xs := by
  induction xs generalizing a with
  | nil => simp [covered]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨_, _, hl, _, ht⟩ := h
    rw [List.length_cons, Nat.succ_mul, covered, add_comm]
    exact Nat.add_le_add hl (ih ht)
theorem threshold_price {K c₀ : ℝ} (hK : 0 < K) (hc : 0 ≤ c₀)
    (hH : 0 < H) (hr : log K / (H : ℝ) ≤ c₀ / 8) (h : Legal ok H a b xs) :
    K ^ xs.length ≤ exp (c₀ / 8 * covered xs) := by
  have hr' := (div_le_iff₀ (by positivity : (0 : ℝ) < H)).mp hr
  have hq : (xs.length : ℝ) * H ≤ covered xs := by exact_mod_cast length_charge h
  calc
    K ^ xs.length = exp ((xs.length : ℝ) * log K) := by rw [exp_nat_mul, exp_log hK]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) xs.length),
        mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ c₀ / 8)]
end Ternary.Cover
end
-- BridgeKraft
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
def token (i : ℕ) := exp (-4 * logGap i)
theorem token_pos (i : ℕ) : 0 < token i := exp_pos _
theorem token_step (i : ℕ) :
    token i ≤ 2/(1+(i:ℝ)) - 2/(1+((i+1:ℕ):ℝ)) := by
  have h : 0 < 1+(i:ℝ) := by positivity
  have hl := log_nonneg (show (1:ℝ) ≤ 1+(i:ℝ) by simp)
  unfold token logGap
  refine (exp_le_exp.mpr (show -4*log (1+(i:ℝ)) ≤ -(2*log (1+(i:ℝ))) by linarith)).trans ?_
  rw [Real.exp_neg,two_mul,exp_add,exp_log h]
  push_cast
  have hp : 0 < 1+((i:ℝ)+1) := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) i]
theorem token_sum (n : ℕ) : ∑ i ∈ range n, token i ≤ 2 := by
  refine (sum_le_sum (s := range n) (fun i _ => token_step i)).trans ?_
  rw [sum_range_sub' (fun i => 2/(1+(i:ℝ)))]
  norm_num
  positivity
theorem token_summable : Summable token :=
  summable_of_sum_range_le (fun i => (token_pos i).le) token_sum
theorem head_cost : exp (-4) ≤ 1/16 := by
  have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hp := pow_le_pow_left₀ (by norm_num) h 4
  rw [← exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hp
def catalog (m : ℕ) : ℕ → ℕ → (Plan → ℝ) → ℝ
  | 0, _, f => f []
  | n+1, a, f => f [] + ∑ g ∈ range (m+1), ∑ b ∈ range (m+1),
      catalog m n (a+g+b) (fun tail => f ((a+g,a+g+b) :: tail))
theorem catalog_nonneg (m n a : ℕ) {f : Plan → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ catalog m n a f := by
  induction n generalizing a f with
  | zero => exact hf []
  | succ n ih =>
    rw [catalog]
    exact add_nonneg (hf []) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => ih _ (fun _ => hf _))
theorem catalog_one {m n a H : ℕ} {p : Plan} {ok : ℕ → ℕ → Prop}
    {f : Plan → ℝ} (hf : ∀ x, 0 ≤ f x) (hp : Legal ok H a m p)
    (hn : p.length ≤ n) : f p ≤ catalog m n a f := by
  induction n generalizing a p f with
  | zero =>
    have he : p=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    exact le_rfl
  | succ n ih =>
    rw [catalog]
    cases p with
    | nil =>
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => catalog_nonneg _ _ _ (fun _ => hf _))
    | cons x xs =>
      obtain ⟨l,r⟩ := x
      obtain ⟨hal,hlr,_,_,ht⟩ := hp
      have hr := (legal_bounds ht).1.trans (legal_bounds ht).2.1
      refine le_trans ?_ (le_add_of_nonneg_left (hf []))
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg
        (fun _ _ => catalog_nonneg _ _ _ (fun _ => hf _)))
          (mem_range.mpr (show l-a < m+1 by omega)))
      refine le_trans ?_ (single_le_sum (fun _ _ => catalog_nonneg _ _ _ (fun _ => hf _))
        (mem_range.mpr (show r-l < m+1 by omega)))
      rw [show a+(l-a)=l by omega, show l+(r-l)=r by omega]
      exact ih (f := fun tail => f ((l,r)::tail)) (fun _ => hf _)
        ht (by simpa using hn)
theorem catalog_bound (m n a : ℕ) {f : Plan → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x, f x ≤ C * exp (-4 * price logSegment logGap a x)) :
    catalog m n a f ≤ 2*C := by
  induction n generalizing a f C with
  | zero =>
    have h := hf []
    simp only [price,mul_zero,exp_zero,mul_one] at h
    exact h.trans (by linarith)
  | succ n ih =>
    have hh (g b : ℕ) :
        catalog m n (a+g+b) (fun tail => f ((a+g,a+g+b) :: tail)) ≤
          2*(C*exp (-4)*token g*token b) := by
      refine ih (a+g+b) (by have hg := token_pos g; have hb := token_pos b; positivity) ?_
      intro tail
      refine (hf _).trans ?_
      rw [price,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,show logSegment b = 1+logGap b from rfl]
      rw [show (-4:ℝ)*(logGap g+(1+logGap b)+price logSegment logGap (a+g+b) tail) =
          -4 + -4*logGap g + -4*logGap b + -4*price logSegment logGap (a+g+b) tail by ring]
      simp only [exp_add,token]
      exact le_of_eq (by ring)
    have he : f [] ≤ C := by simpa only [price,mul_zero,exp_zero,mul_one] using hf []
    rw [catalog]
    refine le_trans (add_le_add he (sum_le_sum fun g _ => sum_le_sum fun b _ => hh g b)) ?_
    have hsum :
        (∑ g ∈ range (m+1), ∑ b ∈ range (m+1), 2*(C*exp (-4)*token g*token b)) =
          2*C*exp (-4)*(∑ g ∈ range (m+1), token g)*(∑ b ∈ range (m+1), token b) := by
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    rw [hsum]
    have hv : 0 ≤ ∑ g ∈ range (m+1), token g := sum_nonneg (fun i _ => (token_pos i).le)
    have he' := mul_le_mul_of_nonneg_left head_cost (by positivity : (0:ℝ) ≤ 2*C)
    have h1 := mul_le_mul he' (token_sum (m+1)) hv (by positivity)
    have h2 := mul_le_mul h1 (token_sum (m+1)) hv (by positivity)
    linarith only [h2,hc]
end MathFind.Bridge
end
-- Ord.OrdinaryBase
noncomputable section
open Real
def ordQ : ℝ := (Real.sqrt 21 - 3)/2
def ordP : ℝ := ordQ * (ordQ/3)
theorem ordQ_range : 791/1000 < ordQ ∧ ordQ < 792/1000 := by
  unfold ordQ
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  constructor <;> nlinarith [Real.sqrt_nonneg 21]
theorem ordQ_pos : 0 < ordQ := by linarith [ordQ_range.1]
theorem ordP_pos : 0 < ordP := by unfold ordP; have := ordQ_pos; positivity
theorem ord_add : ordQ + ordP = 1 := by
  unfold ordP ordQ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
theorem ordQ_le : ordQ ≤ 1 := by linarith [ord_add,ordP_pos]
theorem ordP_le : ordP ≤ 1/4 := by linarith [ord_add,ordQ_range.1]
namespace MathFind.Bridge
def trial : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => ordQ * trial k (fun w => f (false :: w)) +
              ordP * trial k (fun w => f (true :: w))
theorem trial_const (k : ℕ) (a : ℝ) : trial k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trial,ih,← add_mul,ord_add,one_mul]
theorem trial_mul (k : ℕ) (a : ℝ) (f : Word → ℝ) :
    trial k (fun w => a*f w) = a * trial k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [trial,ih,ih,trial]; ring
theorem trial_sub (k : ℕ) (f g : Word → ℝ) :
    trial k (fun w => f w-g w) = trial k f-trial k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [trial,ih,ih,trial,trial]; ring
end MathFind.Bridge
end
-- Ord.BridgeAverages
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
open scoped Classical
theorem trial_mono (k : ℕ) {f g : Word → ℝ} (h : ∀ w, f w ≤ g w) :
    trial k f ≤ trial k g := by
  induction k generalizing f g with
  | zero => exact h []
  | succ k ih =>
    rw [trial,trial]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun w => h (false::w))) ordQ_pos.le)
      (mul_le_mul_of_nonneg_left (ih (fun w => h (true::w))) ordP_pos.le)
theorem trial_add (k : ℕ) (f g : Word → ℝ) :
    trial k (fun w => f w+g w) = trial k f+trial k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [trial,ih,ih,trial,trial]; ring
theorem trial_sum {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → Word → ℝ) :
    trial k (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, trial k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [trial_const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [trial_add,ih]
theorem trial_abs (k : ℕ) (f : Word → ℝ) :
    |trial k f| ≤ trial k (fun w => |f w|) := by
  apply abs_le.mpr
  refine ⟨?_,trial_mono k (fun w => le_abs_self _)⟩
  have hv := trial_mono k (f := fun w => (0:ℝ)) (g := fun w => |f w| + f w)
    (fun w => by linarith [neg_le_abs (f w)])
  rw [trial_const,trial_add] at hv
  linarith only [hv]
theorem catalog_avg (k m n a : ℕ) (f : Plan → Word → ℝ) :
    trial k (fun w => catalog m n a (fun xs => f xs w)) =
    catalog m n a (fun xs => trial k (f xs)) := by
  induction n generalizing a f with
  | zero => rfl
  | succ n ih =>
    simp only [catalog]
    rw [trial_add,trial_sum k _ (fun g w => ∑ b ∈ range (m+1),
      catalog m n (a+g+b) (fun xs => f ((a+g,a+g+b)::xs) w))]
    congr 1
    apply sum_congr rfl
    intro g _
    rw [trial_sum k _ (fun b w => catalog m n (a+g+b)
      (fun xs => f ((a+g,a+g+b)::xs) w))]
    exact sum_congr rfl (fun b _ => ih _ (fun xs => f ((a+g,a+g+b)::xs)))
theorem trial_cover {N H : ℕ} {ok : Word → ℕ → ℕ → Prop}
    (F : Word → ℝ) (f : Plan → Word → ℝ) (hf : ∀ xs w, 0 ≤ f xs w)
    (wit : ∀ w, F w ≠ 0 → ∃ xs, Legal (ok w) H 0 N xs ∧ F w ≤ f xs w)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ xs, trial N (f xs) ≤ C * exp (-4 * price logSegment logGap 0 xs)) :
    trial N F ≤ 2*C := by
  have hu (w : Word) : F w ≤ catalog N N 0 (fun xs => f xs w) := by
    by_cases hz : F w = 0
    · rw [hz]
      exact catalog_nonneg _ _ _ (fun xs => hf xs w)
    obtain ⟨xs,hx,hf'⟩ := wit w hz
    have h1 : Legal (ok w) 1 0 N xs := by
      have hL (a b : ℕ) (ys : Plan) (hy : Legal (ok w) H a b ys) :
          Legal (ok w) 1 a b ys := by
        induction ys generalizing a with
        | nil => exact hy
        | cons y ys ih =>
          obtain ⟨l,r⟩ := y
          obtain ⟨hal,hlr,_,hb,ht⟩ := hy
          exact ⟨hal,hlr,by omega,hb,ih _ ht⟩
      exact hL _ _ _ hx
    have hl := length_charge h1
    have hcov := (legal_bounds hx).2.2
    exact hf'.trans (catalog_one (fun xs => hf xs w) hx (by omega))
  have hv := trial_mono N hu
  rw [catalog_avg] at hv
  exact hv.trans (catalog_bound N N 0 hc bound)
def bad (d : ℕ) (w : Word) : ℕ → ℕ → Prop :=
  high d (fun i => ones (w.take i))
def allowed (d H N : ℕ) (ε : ℝ) (xs : Plan) (w : Word) : Prop :=
  Allowed (bad d w) logSegment logGap ε H 0 N xs
def cover (d H N : ℕ) (ε : ℝ) (w : Word) : ℝ :=
  S (bad d w) ε H 0 N
def mark (p : Prop) : ℝ := if p then 1 else 0
theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num
theorem pay_plan {d H N : ℕ} {ε c u K : ℝ} (hc : 0 < c) (he : 4*ε ≤ c/4)
    (hK : 0 ≤ K) (f : Plan → Word → ℝ)
    (hb : ∀ xs, trial N (f xs) ≤ K * exp (-(3*c/4) * covered xs))
    (hs : ∀ xs w, f xs w ≠ 0 → allowed d H N ε xs w ∧ u ≤ covered xs) (xs : Plan) :
    trial N (f xs) ≤ K * exp (-(c/2) * u) * exp (-4 * price logSegment logGap 0 xs) := by
  by_cases hz : ∀ w, f xs w = 0
  · rw [show f xs = (fun _ => 0) from funext hz,trial_const]
    positivity
  obtain ⟨w,hw⟩ := not_forall.mp hz
  obtain ⟨⟨_,hp⟩,hu⟩ := hs xs w hw
  have hcost := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (covered xs))
  refine (hb xs).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hK
  apply exp_le_exp.mpr
  linarith only [hp,hcost,mul_le_mul_of_nonneg_left hu hc.le]
def ListProbability (d H N : ℕ) (ε c : ℝ) : Prop :=
  ∀ xs, trial N (fun w => mark (allowed d H N ε xs w)) ≤ exp (-c * covered xs)
theorem cover_tail {d H N : ℕ} {ε c : ℝ} (hc : 0 < c) (he : 4*ε ≤ c/4)
    (hp : ListProbability d H N ε c) (u : ℝ) :
    trial N (fun w => mark (u ≤ cover d H N ε w)) ≤ 2 * exp (-(c/2)*u) := by
  let f : Plan → Word → ℝ := fun xs w =>
    mark (allowed d H N ε xs w ∧ u ≤ covered xs)
  have hn : ∀ xs w, 0 ≤ f xs w := fun _ _ => mark_nonneg _
  have hw (w : Word) (hz : mark (u ≤ cover d H N ε w) ≠ 0) :
      ∃ xs, Legal (bad d w) H 0 N xs ∧ mark (u ≤ cover d H N ε w) ≤ f xs w := by
    obtain ⟨xs,hx,heq⟩ := best_attained (bad d w) logSegment logGap ε H (Nat.zero_le N)
    have hv : u ≤ cover d H N ε w := by
      by_contra h
      simp [mark,h] at hz
    have hu : u ≤ (covered xs : ℝ) := by rw [heq]; exact hv
    have ha : allowed d H N ε xs w := hx
    exact ⟨xs,hx.1,by simp [f,mark,ha,hv,hu]⟩
  have hb (xs : Plan) : trial N (f xs) ≤ 1 * exp (-(3*c/4) * covered xs) := by
    refine le_trans ?_ ((hp xs).trans ?_)
    · apply trial_mono
      intro w
      simp only [f,mark]
      by_cases ha : allowed d H N ε xs w
      · simp only [ha,true_and,ite_true]
        split <;> norm_num
      · simp [ha]
    · rw [one_mul]
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hs (xs : Plan) (w : Word) (hz : f xs w ≠ 0) :
      allowed d H N ε xs w ∧ u ≤ covered xs := by
    by_contra h
    simp [f,mark,h] at hz
  have ha := trial_cover _ f hn hw (mul_nonneg zero_le_one (exp_pos _).le)
    (pay_plan hc he zero_le_one f hb hs)
  simpa only [one_mul] using ha
end MathFind.Bridge
end
-- Ord.BridgeDecay
noncomputable section
namespace MathFind.Bridge
open Finset Filter Real Ternary.Cover
def sizeLog (d j h : ℕ) : ℝ :=
  log (2 + ((j+2:ℕ):ℝ) + (((h+1)*d:ℕ):ℝ))
def decay (d : ℕ) (c : ℝ) (p : ℕ × ℕ) :=
  exp (-c * (sizeLog d p.1 p.2)^2)
theorem product_tokens : Summable (fun p : ℕ × ℕ => token p.1 * token p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (token_pos p.1).le (token_pos p.2).le)]
  constructor
  · exact fun i => token_summable.mul_left (token i)
  · simp only [tsum_mul_left]
    exact token_summable.mul_right _
theorem decay_le {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) (j h : ℕ) :
    decay d c (j,h) ≤ exp (16/c) * (token j * token h) := by
  have hhd : (h:ℝ)+1 ≤ (((h+1)*d:ℕ):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (h+1) hd
  have h1 : logGap j ≤ sizeLog d j h := by
    apply log_le_log (by positivity)
    push_cast
    push_cast at hhd
    linarith
  have h2 : logGap h ≤ sizeLog d j h := by
    apply log_le_log (by positivity)
    push_cast
    push_cast at hhd
    linarith
  unfold decay token
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have hq : 8 * sizeLog d j h - c * (sizeLog d j h)^2 ≤ 16/c := by
    rw [le_div_iff₀ hc]
    nlinarith only [sq_nonneg (c*sizeLog d j h - 4)]
  dsimp only
  linarith only [h1,h2,hq]
theorem decay_summable {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    Summable (decay d c) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun p => decay_le hd hc p.1 p.2)
    (product_tokens.mul_left (exp (16/c)))
def geoCost : ℝ := 2*(1-exp (-1/2))⁻¹
theorem bins_decay (s : Finset ℕ) {C y : ℝ} (hc : 0 < C)
    (hs : ∀ m ∈ s, y ≤ C*m) :
    (∑ m ∈ s, 2*exp (-(m:ℝ))) ≤ geoCost * exp (-(1/(2*C))*y) := by
  have hsum := (hasSum_geometric_of_lt_one (exp_pos (-1/2)).le
    (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)/2 < 0))).mul_left (2:ℝ)
  have hn (m : ℕ) (_ : m ∉ s) : 0 ≤ 2*exp (-1/2)^m := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hsum.summable.sum_le_tsum s hn).trans_eq hsum.tsum_eq) (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro m hm
  rw [mul_assoc,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have hh : y / (2*C) ≤ (m:ℝ)/2 :=
    (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith only [hs m hm])
  rw [neg_mul,one_div,← div_eq_inv_mul]
  linarith only [hh]
end MathFind.Bridge
end
-- Ord.BridgeClose
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
open scoped Classical
def gapMass (d H N : ℕ) (ε : ℝ) (xs : Plan) (w : Word) : ℝ :=
  (((gaps 0 N xs).map fun g => S (bad d w) ε H g.1 g.2).sum : ℕ)
def closeEvent (d N : ℕ) (H : ℕ → ℕ) (L : ℕ) (ε δ u : ℝ) (w : Word) : Prop :=
  CloseAt (fun i => cover d (H i) N ε w) δ u L
def flag (d j h : ℕ) (x : ℤ) (w : Word) : ℝ :=
  if ones (w.take (h*d)) ≤ j then score j x w else 0
def fixedGap (d N : ℕ) (H : ℕ → ℕ) (ε δ : ℝ) (i : ℕ) (xs : Plan)
    (w : Word) : Prop :=
  allowed d (H (i+1)) N ε xs w ∧ gapMass d (H i) N ε xs w ≤ δ * covered xs
def fixedCost (d j h : ℕ) (x : ℤ) (H : ℕ → ℕ) (ε δ : ℝ) (i : ℕ)
    (xs : Plan) (w : Word) : ℝ :=
  mark (fixedGap d ((h+1)*d) H ε δ i xs w) * |flag d j h x w|
def GapInput (d j h : ℕ) (x : ℤ) (H : ℕ → ℕ) (L : ℕ)
    (K : ℕ → ℝ) (ε δ c A : ℝ) : Prop :=
  ∀ i < L, ∀ xs, (∃ w, allowed d (H (i+1)) ((h+1)*d) ε xs w) →
    trial ((h+1)*d) (fixedCost d j h x H ε δ i xs) ≤
      2 * exp ((-c+A*δ)*covered xs) * K i ^ (xs.length+1)
theorem gap_pay {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ c A : ℝ}
    (hc : 0 < c) (ha : A*δ ≤ c/8) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c/8)
    (hg : GapInput d j h x H L K ε δ c A)
    (i : ℕ) (hi : i<L) (xs : Plan) :
    trial ((h+1)*d) (fixedCost d j h x H ε δ i xs) ≤
      2 * K i * exp (-(3*c/4) * covered xs) := by
  by_cases hz : ∃ w, allowed d (H (i+1)) ((h+1)*d) ε xs w
  · refine (hg i hi xs hz).trans ?_
    obtain ⟨w,hl,_⟩ := hz
    have hs := threshold_price (hk i) hc.le
      ((Nat.zero_le _).trans_lt (hh (Nat.lt_succ_self i))) (hr i) hl
    have he : exp ((-c+A*δ)*covered xs) * exp (c/8*covered xs) ≤
        exp (-(3*c/4)*covered xs) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have ht := (mul_le_mul_of_nonneg_left hs
      (exp_pos ((-c+A*δ)*covered xs)).le).trans he
    rw [pow_succ]
    have hki := hk i
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht
      (by positivity : (0:ℝ) ≤ 2*K i))
  · have he : fixedCost d j h x H ε δ i xs = (fun _ => 0) := by
      funext w
      have h0 : ¬fixedGap d ((h+1)*d) H ε δ i xs w := fun hw => hz ⟨w,hw.1⟩
      simp [fixedCost,mark,h0]
    rw [he,trial_const]
    have hki := hk i
    positivity
def portion (d j h : ℕ) (x : ℤ) (H : ℕ → ℕ) (ε δ u : ℝ)
    (i : ℕ) (w : Word) : ℝ :=
  mark (∃ xs, fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs) * |flag d j h x w|
theorem portion_pay {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ c A : ℝ}
    (hc : 0 < c) (ha : A*δ ≤ c/8) (he : 4*ε ≤ c/4) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c/8)
    (hg : GapInput d j h x H L K ε δ c A) (u : ℝ)
    (i : ℕ) (hi : i<L) :
    trial ((h+1)*d) (portion d j h x H ε δ u i) ≤
      4 * K i * exp (-(c/2) * u) := by
  let f := fun xs w =>
    mark (fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs) * |flag d j h x w|
  have hn : ∀ xs w, 0 ≤ f xs w := fun _ _ => mul_nonneg (mark_nonneg _) (abs_nonneg _)
  have hw (w : Word) (hz : portion d j h x H ε δ u i w ≠ 0) :
      ∃ xs, Legal (bad d w) (H (i+1)) 0 ((h+1)*d) xs ∧
        portion d j h x H ε δ u i w ≤ f xs w := by
    have ht : ∃ xs, fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs := by
      by_contra h0
      simp [portion,mark,h0] at hz
    obtain ⟨xs,hx,hu⟩ := ht
    have ht : ∃ ys, fixedGap d ((h+1)*d) H ε δ i ys w ∧ u ≤ covered ys := ⟨xs,hx,hu⟩
    exact ⟨xs,hx.1.1,by simp [portion,mark,f,ht,hx,hu]⟩
  have hb (xs : Plan) : trial ((h+1)*d) (f xs) ≤ 2*K i*exp (-(3*c/4) * covered xs) := by
    refine le_trans ?_ (gap_pay hc ha hk hh hr hg i hi xs)
    apply trial_mono
    intro w
    unfold f fixedCost mark
    by_cases ht : fixedGap d ((h+1)*d) H ε δ i xs w
    · by_cases hu : u ≤ (covered xs : ℝ) <;> simp [ht,hu]
    · simp [ht]
  have hs (xs : Plan) (w : Word) (hz : f xs w ≠ 0) :
      allowed d (H (i+1)) ((h+1)*d) ε xs w ∧ u ≤ covered xs := by
    have hx : fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs := by
      by_contra h0
      simp [f,mark,h0] at hz
    exact ⟨hx.1.1,hx.2⟩
  have hp : 0 ≤ 2*K i := mul_nonneg (by norm_num) (hk i).le
  have ht := trial_cover _ f hn hw (mul_nonneg hp (exp_pos _).le)
    (pay_plan hc he hp f hb hs)
  exact ht.trans_eq (by ring)
end MathFind.Bridge
end
-- Ord.BridgeEnd
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover ApplegateLagarias
open scoped Classical
def cutoff (d j h : ℕ) (σ C : ℝ) := σ * (sizeLog d j h)^2 / C
def fee (d N : ℕ) (H : ℕ → ℕ) (L : ℕ) (ε δ u σ F : ℝ) (m : ℕ) :=
  exp (F*m) * trial N (fun w => mark
    (¬closeEvent d N H L ε δ u w ∧ σ*m ≤ cover d (H L) N ε w))
theorem fee_bound {d N L : ℕ} {H : ℕ → ℕ} {ε δ u σ F c : ℝ}
    (hc : 0 < c) (he : 4*ε ≤ c/4) (hd : 0 < δ) (hl : 0 < L)
    (hL : F+1 < c/2*σ*(1+δ)^L)
    (hp : ListProbability d (H 0) N ε c) (m : ℕ) (hm : u ≤ σ*m) :
    fee d N H L ε δ u σ F m ≤ 2*exp (-(m:ℝ)) := by
  have ht := cover_tail hc he hp ((1+δ)^L*(σ*m))
  unfold fee
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ ht) (exp_pos _).le).trans ?_
  · apply trial_mono
    intro w
    by_cases hh : ¬closeEvent d N H L ε δ u w ∧ σ*m ≤ cover d (H L) N ε w
    · have ha : (1+δ)^L*(σ*m) ≤ cover d (H 0) N ε w :=
        (complement (s := fun i => cover d (H i) N ε w) hd.le hl hm hh.2 hh.1).le
      simp [mark,hh,ha]
    · rw [show mark (¬closeEvent d N H L ε δ u w ∧ σ*m ≤ cover d (H L) N ε w) = 0
        by simp [mark,hh]]
      exact mark_nonneg _
  · rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hL.le (Nat.cast_nonneg (α := ℝ) m)]
def separatedCost (d j h : ℕ) (x : ℤ) (H J : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :=
  mark (allowed d J ((h+1)*d) ε xs w) *
  exp (-A * gapMass d H ((h+1)*d) ε xs w) * |flag d j h x w|
theorem fixed_to_gap {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ}
    {ε δ c A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ i < L, ∀ xs, (∃ w, allowed d (H (i+1)) ((h+1)*d) ε xs w) →
      trial ((h+1)*d) (separatedCost d j h x (H i) (H (i+1)) ε A xs) ≤
        2*exp (-c*covered xs)*K i^(xs.length+1)) :
    GapInput d j h x H L K ε δ c A := by
  intro i hi xs hx
  let N := (h+1)*d
  let f := separatedCost d j h x (H i) (H (i+1)) ε A xs
  have hh (w : Word) : fixedCost d j h x H ε δ i xs w ≤
      exp (A*δ*covered xs) * f w := by
    unfold fixedCost f separatedCost
    by_cases hw : fixedGap d N H ε δ i xs w
    · have hm : mark (fixedGap d N H ε δ i xs w) = 1 := by simp [mark,hw]
      have hn : mark (allowed d (H (i+1)) N ε xs w) = 1 := by simp [mark,hw.1]
      unfold N at hm hn
      rw [hm,hn,one_mul,one_mul,← mul_assoc,← exp_add]
      apply le_mul_of_one_le_left (abs_nonneg _)
      apply one_le_exp
      have hq := mul_le_mul_of_nonneg_left hw.2 ha
      unfold N at hq
      linarith
    · have hm : mark (fixedGap d N H ε δ i xs w) = 0 := by simp [mark,hw]
      unfold N at hm
      rw [hm,zero_mul]
      exact mul_nonneg (exp_pos _).le (mul_nonneg
        (mul_nonneg (mark_nonneg _) (exp_pos _).le) (abs_nonneg _))
  have hu := trial_mono N hh
  rw [trial_mul] at hu
  refine hu.trans (le_trans (mul_le_mul_of_nonneg_left (hg i hi xs hx) (exp_pos _).le) ?_)
  rw [show (-c+A*δ)*(covered xs:ℝ) = A*δ*covered xs + -c*covered xs by ring,exp_add]
  exact le_of_eq (by ring)
end MathFind.Bridge
end
-- Ternary.ControlledWords
noncomputable section
namespace Ternary.Syracuse.Controlled
open Finset Filter Real
open scoped Topology
open Ternary.ModBlock Ternary.Words Ternary.Syracuse.Rows
open Ternary.Syracuse.Geometric (tag tail slope tag_tail short_tag separated_row)
structure Profile where
  size : ℕ
  prob : Fin size → ℝ
structure Valid (θ : Profile) : Prop where
  law : Law θ.prob
  atom : ∀ i, θ.prob i ≤ (3:ℝ)⁻¹
  exp : ∑ i, θ.prob i * (9/8:ℝ)^(i.val+1) ≤ 3
variable {θ : Profile} {n m : ℕ} {q : ℝ}
def mass (θ : Profile) (n : ℕ) : (Fin n → Fin θ.size) → ℝ := iid θ.prob n
def mu (θ : Profile) : Family 3 := (model θ.size).dist θ.prob
theorem mass_law (hθ : Valid θ) (n : ℕ) : Law (mass θ n) := iid_law hθ.law _
theorem tower (hθ : Valid θ) (hq : 1 < q) : Tower (mu θ) q :=
  (model θ.size).tower hθ.law hq
theorem mu_law (hθ : Valid θ) (n : ℕ) : Law (mu θ n) := (model θ.size).dist_law hθ.law n
theorem input_moment (hθ : Valid θ) (hq : 1 < q) (n : ℕ) :
    moment q (mass θ n) ≤ (3:ℝ)^(-((q-1)*n)) := by
  obtain ⟨i,_⟩ := hθ.law.exists_pos
  let _ : Nonempty (Fin θ.size) := ⟨i⟩
  have hw := hθ.law
  have hpeak : peak (θ.prob) ≤ (3:ℝ)⁻¹ := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (θ.prob)
    exact h.le.trans (hθ.atom i)
  have hm := (peak_sandwich hw hq).2.trans
    (Real.rpow_le_rpow (peak_pos hw).le hpeak (sub_nonneg.mpr hq.le))
  rw [mass, iid_moment hw, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3), ← inv_pow]
  rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3)] at hm
  exact pow_le_pow_left₀ (moment_pos hw q).le hm n
theorem product_exp (hθ : Valid θ) (n : ℕ) :
    (∑ v, mass θ n v * (9/8:ℝ)^(letters v).sum) ≤ 3^n := by
  let f := fun i : Fin θ.size => θ.prob i * (9/8:ℝ)^(i.val+1)
  have he (v : Fin n → Fin θ.size) :
      mass θ n v * (9/8:ℝ)^(letters v).sum = ∏ j, f (v j) := by
    simp only [mass, iid, letters, List.sum_reverse, List.sum_ofFn, f,
      prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => f), prod_const, card_univ, Fintype.card_fin]
  have h0 : 0 ≤ ∑ i, f i :=
    sum_nonneg fun i _ => mul_nonneg (hθ.law.nonneg _) (by positivity)
  exact pow_le_pow_left₀ h0 hθ.exp n
theorem tail_mass (hθ : Valid θ) (n : ℕ) :
    (∑ v, if 20*n < (letters v).sum then mass θ n v else 0) ≤ ((3:ℝ)⁻¹)^n := by
  apply le_of_mul_le_mul_left _ (show 0 < (9/8:ℝ)^(20*n) by positivity)
  rw [mul_sum]
  refine le_trans ?_ ((product_exp hθ n).trans ?_)
  · apply sum_le_sum
    intro v _
    have h0 := (mass_law hθ n).nonneg v
    split
    next hs =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hs.le) h0
    next => exact (mul_zero _).le.trans (mul_nonneg h0 (by positivity))
  · rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
theorem tag_mass (hθ : Valid θ) (n : ℕ) :
    push tag (mass θ n) (tail n) ≤ (3:ℝ)⁻¹^n := by
  simpa only [push, tag_tail] using tail_mass hθ n
theorem tag_charge (hθ : Valid θ) (hq : 1 < q) (n : ℕ) :
    (push tag (mass θ n) (tail n))^q ≤ (3:ℝ)^(-((q-1)*n)) := by
  have he := Real.rpow_le_rpow (((mass_law hθ n).push tag).nonneg _) (tag_mass hθ n)
    (zero_lt_one.trans hq).le
  refine he.trans ?_
  rw [inv_pow, Real.inv_rpow (by positivity : 0 ≤ (3:ℝ)^n), ← Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])
theorem component (hθ : Valid θ) (hq : 1 < q) (y : ZMod (3^n)) (i : Fin (20*n+2)) :
    Component (mu θ) q m
      (mix (slope m) ((model θ.size).offset n m)
        (row (mass θ n) (pair ((model θ.size).code n) tag) (y,i)) (mu θ m))
      (cost (mass θ n) ((model θ.size).code n) tag ((model θ.size).offset n m) (tail n) q y i) := by
  let f := pair ((model θ.size).code n) tag
  let a := row (mass θ n) f (y,i)
  have hw := mass_law hθ n
  have ha : Law a := row_law hw f _
  unfold cost
  split
  next => exact Or.inl ⟨rfl, mix_moment _ _ ha (mu_law hθ _) hq⟩
  next hh =>
    obtain ⟨hi,hp⟩ := not_or.mp hh
    have hw' : 0 < push f (mass θ n) (y,i) := lt_of_le_of_ne
      ((hw.push f).nonneg _) (Ne.symm hp)
    let u := (unit_two m i.val).unit
    have he (v : Fin n → Fin θ.size) (hv : 0 < a v) : slope m v = u := by
      have h : tag v = i := congrArg Prod.snd (row_support f _ hw' hv)
      exact congrArg (fun d => (unit_two m d).unit) (short_tag h hi).1
    refine Or.inr ⟨push ((model θ.size).offset n m) a,u,0,ha.push _,?_,rfl⟩
    simp only [add_zero]
    exact mix_convolution _ _ ha _ _ he
theorem joint_recombine (hθ : Valid θ) (n m : ℕ) (y : ZMod (3^n)) (z : ZMod (3^m)) :
    push (splitEquiv 3 n m) (mu θ (n+m)) (y,z) =
      ∑ i, push (pair ((model θ.size).code n) tag) (mass θ n) (y,i) *
        mix (slope m) ((model θ.size).offset n m)
          (row (mass θ n) (pair ((model θ.size).code n) tag) (y,i)) (mu θ m) z := by
  rw [recombine _ _ (mass_law hθ _)]
  refine ((model θ.size).split_distribution (θ.prob) n m y z).trans ?_
  apply sum_congr rfl
  intro v _
  by_cases h : (model θ.size).code n v = y
  · rw [← h]
    rfl
  · simp only [h,ite_false,mul_zero]
theorem grouped (hθ : Valid θ) (hq : 1 < q) (n : ℕ) :
    Grouped (mu θ) q n (20*n) (20*n+2) (2*(3:ℝ)^(-((q-1)*n))) := by
  let f := (model θ.size).code n
  let g := (model θ.size).offset n (20*n)
  let w := mass θ n
  let a := row w (pair f tag)
  have hw : Law w := mass_law hθ n
  refine ⟨fun y i => push (pair f tag) w (y,i),
    fun y i => mix (slope (20*n)) g (a (y,i)) (mu θ (20*n)),
    cost w f tag g (tail n) q, fun y i => (hw.push _).nonneg _, ?_,
    fun y i => mix_law _ _ (row_law hw _ _) (mu_law hθ _),
    fun y i => component hθ hq y i, joint_recombine hθ _ _, ?_⟩
  · intro y
    exact congrFun (left_push f tag w) y
  · have hc := total_charge hw hq f tag g (tail n) separated_row
    refine hc.trans ?_
    rw [two_mul]
    exact add_le_add (input_moment hθ hq n) (tag_charge hθ hq n)
end Ternary.Syracuse.Controlled
end
-- Ternary.ControlledEnvelope
noncomputable section
namespace Ternary.Syracuse.Controlled
open Finset Filter Real
open scoped Topology
variable {θ : Profile} {n m : ℕ} {q : ℝ}
open Ternary.ModBlock
variable {β γ ω : ℝ}
def Good (q β : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Profile, Valid θ → log (moment q (mu θ n)) ≤ -β*n*log 3
def rates (q : ℝ) := {β : ℝ | β ≤ q-1 ∧ Good q β}
def exponent (q : ℝ) := sSup (rates q)
theorem good_zero (hq : 1 < q) : Good q 0 := by
  refine ⟨0,?_⟩
  intro n _ θ hθ
  have ha := mu_law hθ n
  have hh : moment q (mu θ n) ≤ 1 := by
    apply le_trans _ ha.total.le
    exact sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (ha.nonneg i)
      (ha.le_one i) hq.le
  rw [neg_zero, zero_mul, zero_mul]
  exact Real.log_nonpos (moment_pos ha q).le hh
theorem rate_le (h : β ∈ rates q) : β ≤ exponent q :=
  le_csSup (show BddAbove (rates q) from ⟨q-1,fun _ ha => ha.1⟩) h
theorem exponent_bounds (hq : 1 < q) : 0 ≤ exponent q ∧ exponent q ≤ q-1 := by
  have h0 : (0:ℝ) ∈ rates q := ⟨sub_nonneg.mpr hq.le, good_zero hq⟩
  exact ⟨rate_le h0, csSup_le ⟨0,h0⟩ (fun _ ha => ha.1)⟩
theorem good_mono (h : Good q β) (hγ : γ ≤ β) : Good q γ := by
  obtain ⟨N,hh⟩ := h
  refine ⟨N,?_⟩
  intro n hn θ hθ
  exact (hh n hn θ hθ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _))
    (Real.log_pos (by norm_num : (1:ℝ) < 3)).le)
theorem good_of_lt (hq : 1 < q) (hβ : β < exponent q) : Good q β := by
  have h0 : (rates q).Nonempty := ⟨0,sub_nonneg.mpr hq.le,good_zero hq⟩
  obtain ⟨γ,hγ,h⟩ := exists_lt_of_lt_csSup h0 hβ
  exact good_mono hγ.2 h.le
def admissible (n : ℕ) (a : ZMod (3^n) → ℝ) : Prop := ∃ θ : Profile, Valid θ ∧ a = mu θ n
theorem whole (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a, admissible n a → log (moment q a) ≤ -β*n*log 3 := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N,?_⟩
  rintro n hn _ ⟨θ,hθ,rfl⟩
  exact h n hn θ hθ
theorem windows (hq : 1 < q) (β : ℝ) (hβ : β < exponent q) :
    ∃ D : ℕ, 0 < D ∧ ∀ n ≥ D, ∀ a, admissible n a → Regular a D q β := by
  obtain ⟨N,h⟩ := good_of_lt hq hβ
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  rintro n _ _ ⟨θ,hθ,rfl⟩
  have he := h (N+1) (Nat.le_succ _) θ hθ
  exact (tower hθ hq).regular (by simpa using he) _
theorem fresh_gain (hq : 1 < q) (hσ : exponent q < q-1) (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ θ : Profile, Valid θ →
      FlatAt (mu θ) q ω
        ((3:ℝ)^(-((exponent q+c)*m)) / moment q (mu θ m)) m := by
  obtain ⟨c,hc,N,hu⟩ := envelope_affine admissible hq hσ hω (whole hq) (windows hq)
  refine ⟨c,hc,N,?_⟩
  intro m hm θ hθ b u v hb hcap
  have ha := mu_law hθ m
  have hcap' (y) : b y ≤ ((3:ℕ):ℝ)^(-(ω*m)) := hcap y
  have he := hu m hm (mu θ m) b ⟨θ,hθ,rfl⟩ ha hb hcap' u v
  rw [div_mul_cancel₀ _ (moment_pos ha q).ne', affine_moment]
  rw [affine_moment] at he
  let b' := b ∘ (Units.mulLeft u).symm
  have hb' : Law b' := ⟨fun _ => hb.nonneg _, (Equiv.sum_comp _ b).trans hb.total⟩
  have hp : (0:ℝ) < 3 := by norm_num
  change moment q (convolve (mu θ m) b') ≤ (3:ℝ)^(-((exponent q+c)*m))
  rw [← Real.log_le_log_iff (moment_pos (ha.convolve hb') q)
      (rpow_pos_of_pos hp _), Real.log_rpow hp, ← neg_mul]
  simpa only [Nat.cast_ofNat] using he
end Ternary.Syracuse.Controlled
end
-- Ternary.ControlledPeak
noncomputable section
namespace Ternary.Syracuse.Controlled
open Finset Filter Real
open scoped Topology
variable {θ : Profile} {n m : ℕ} {q : ℝ}
open Ternary.ModBlock
variable {ω c δ ε σ : ℝ}
theorem cut_bound (hθ : Valid θ) (hq : 1 < q) (hω : 0 < ω)
    (h1 : 2*δ ≤ c*20) (h2 : δ + (δ+q*ω)*20 ≤ q-1-σ)
    (hf : FlatAt (mu θ) q ω
      ((3:ℝ)^(-((σ+c)*(20*n : ℕ))) / moment q (mu θ (20*n))) (20*n))
    (hpref : log (moment q (mu θ n)) ≤ -(σ-δ)*n*log 3)
    (hsuff : log (moment q (mu θ (20*n))) ≤ -(σ-δ)*(20*n : ℕ)*log 3) :
    log (moment q (mu θ (n+20*n))) ≤ (-σ*(n+20*n : ℕ) - δ*n)*log 3 +
      (log 3 + (q-1)*log ((20*n+2 : ℕ) : ℝ)) := by
  let Z := fun j => moment q (mu θ j)
  let F := (3:ℝ)^(-((σ+c)*(20*n : ℕ)))
  let W := (3:ℝ)^(-((q-1)*n))
  let T := (3:ℝ)^(-σ*(n+20*n : ℕ) - δ*n)
  let R := (3:ℝ)^(q*ω*(20*n : ℕ))
  let r := ((20*n+2 : ℕ) : ℝ)
  have hz (j) : 0 < Z j := moment_pos (mu_law hθ _) q
  have hp : (0:ℝ) < 3 := by norm_num
  have hF : 0 < F := rpow_pos_of_pos hp _
  have hT : 0 < T := rpow_pos_of_pos hp _
  have hR : 0 < R := rpow_pos_of_pos hp _
  have hW : 0 < W := rpow_pos_of_pos hp _
  have hr : 0 < r := by unfold r; positivity
  have hu : 0 ≤ (n : ℝ) * log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le
  have hl : F * Z n ≤ T := by
    rw [← Real.log_le_log_iff (mul_pos hF (hz n)) hT, Real.log_mul hF.ne' (hz n).ne']
    unfold F T Z
    rw [Real.log_rpow hp, Real.log_rpow hp]
    push_cast
    linarith only [hpref, mul_le_mul_of_nonneg_right h1 hu]
  have hh : Z (20*n) * R * W ≤ T := by
    rw [← Real.log_le_log_iff (mul_pos (mul_pos (hz _) hR) hW) hT,
      Real.log_mul (mul_pos (hz _) hR).ne' hW.ne', Real.log_mul (hz _).ne' hR.ne']
    unfold Z R W T
    rw [Real.log_rpow hp, Real.log_rpow hp, Real.log_rpow hp]
    push_cast at hsuff ⊢
    linarith only [hsuff, mul_le_mul_of_nonneg_right h2 hu]
  have hb := (grouped hθ hq n).bound (tower hθ hq) hq hω
    (div_nonneg hF.le (hz (20*n)).le) hf
  have hb' : Z (n+20*n) ≤ r^(q-1) * (3 * T) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hr.le _))
    change (F / Z (20*n) * Z n + R * (2*W)) * Z (20*n) ≤ 3*T
    have he : F / Z (20*n) * Z n * Z (20*n) = F * Z n := by
      rw [mul_right_comm, div_mul_cancel₀ _ (hz _).ne']
    rw [add_mul, he]
    linarith only [hl,hh]
  have hh' := Real.log_le_log (hz _) hb'
  rw [Real.log_mul (rpow_pos_of_pos hr _).ne' (mul_pos hp hT).ne',
    Real.log_mul hp.ne' hT.ne', Real.log_rpow hr] at hh'
  unfold T at hh'
  rw [Real.log_rpow hp] at hh'
  change log (Z (n+20*n)) ≤ _ + (log 3 + (q-1)*log r)
  linarith only [hh']
theorem improved_cuts (hq : 1 < q) (hgap : exponent q < q-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Profile, Valid θ →
      log (moment q (mu θ (n+20*n))) ≤ (-exponent q*(n+20*n : ℕ) - δ*n)*log 3 := by
  let g := q-1-exponent q
  have hg : 0 < g := sub_pos.mpr hgap
  let ω := g / (80*q)
  have hden : 0 < 80*q := by positivity
  have hω : 0 < ω := div_pos hg hden
  have he : 80*q*ω = g := mul_div_cancel₀ _ hden.ne'
  obtain ⟨c,hc,M,hf⟩ := fresh_gain hq hgap hω
  let δ := min (c/2) (g/80)
  have hδ : 0 < δ := lt_min (half_pos hc) (by positivity)
  have hl : δ ≤ c/2 := min_le_left _ _
  have hu : δ ≤ g/80 := min_le_right _ _
  have h1 : 2*δ ≤ c*20 := by linarith only [hl,hc]
  have h2 : δ + (δ+q*ω)*20 ≤ g := by linarith only [hu, he, hg]
  obtain ⟨N,hgood⟩ := good_of_lt hq (sub_lt_self _ hδ)
  obtain ⟨P,hp⟩ := eventually_atTop.mp (polynomial_loss 3 20 hq (half_pos hδ))
  refine ⟨δ/2,half_pos hδ,max M (max N P),?_⟩
  intro n hn θ hθ
  have h := cut_bound hθ hq hω h1 h2 (hf (20*n) (by omega) θ hθ)
    (hgood n (by omega) θ hθ) (hgood (20*n) (by omega) θ hθ)
  have h' := hp n (by omega)
  simp only [Nat.cast_ofNat] at h'
  linarith only [h,h']
theorem improve (hq : 1 < q) (hδ : 0 < δ) (hσ : 0 ≤ σ) {N : ℕ}
    (h : ∀ n ≥ N, ∀ θ : Profile, Valid θ →
      log (moment q (mu θ (n+20*n))) ≤ (-σ*(n+20*n : ℕ) - δ*n)*log 3) :
    Good q (σ + δ/42) := by
  refine ⟨21 * max N (Nat.ceil (42*(σ+δ/42)/δ)),?_⟩
  intro r hr θ hθ
  let n := r / 21
  have hn : max N (Nat.ceil (42*(σ+δ/42)/δ)) ≤ n :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 21)).mpr (by rw [Nat.mul_comm]; exact hr)
  have h1 : N ≤ n := (le_max_left _ _).trans hn
  have h2 : 42*(σ+δ/42) ≤ n*δ := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hk : n+20*n ≤ r := by unfold n; omega
  have hh : (r : ℝ) ≤ 21*(n+1) := by
    exact_mod_cast (show r ≤ 21*(n+1) by unfold n; omega)
  have hu := moment_push_ge (mu_law hθ r) hq (ModBlock.low (n+20*n))
  rw [(tower hθ hq).compatible hk] at hu
  have hl := (Real.log_le_log (moment_pos (mu_law hθ r) q) hu).trans (h n h1 θ hθ)
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le)
  have hb : 0 ≤ σ+δ/42 := by linarith only [hσ,hδ]
  push_cast
  linarith only [h2, mul_le_mul_of_nonneg_left hh hb]
theorem exponent_eq (hq : 1 < q) : exponent q = q-1 := by
  obtain ⟨h0,h1⟩ := exponent_bounds hq
  refine le_antisymm h1 ?_
  by_contra! hgap
  obtain ⟨δ,hδ,N,h⟩ := improved_cuts hq hgap
  have hu := improve hq hδ h0 h
  have hh := good_mono hu (min_le_right (q-1) _)
  have hl := rate_le (β := min (q-1) (exponent q+δ/42)) ⟨min_le_left _ _,hh⟩
  exact (lt_min hgap (lt_add_of_pos_right _ (by positivity : 0 < δ/42))).not_ge hl
theorem peak_bound (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Profile, Valid θ → ∀ t : ZMod (3^n),
      mu θ n t ≤ (3:ℝ)^(-((1-ε)*n)) := by
  let q := 2 + ε⁻¹
  have hq : 1 < q := by unfold q; linarith only [inv_pos.mpr hε]
  have hqε : q*(1-ε) < exponent q := by
    rw [exponent_eq hq]
    unfold q
    linarith only [hε, inv_mul_cancel₀ hε.ne']
  obtain ⟨N,h⟩ := good_of_lt hq hqε
  refine ⟨N,?_⟩
  intro n hn θ hθ t
  have ha := mu_law hθ n
  have hp : (0:ℝ) < 3 := by norm_num
  have ht : mu θ n t ^ q ≤ moment q (mu θ n) :=
    single_le_sum (f := fun y => mu θ n y ^ q)
      (fun y _ => rpow_nonneg (ha.nonneg y) _) (mem_univ t)
  apply (Real.rpow_le_rpow_iff (ha.nonneg t) (rpow_nonneg hp.le _)
    (zero_lt_one.trans hq)).mp
  rw [← Real.rpow_mul hp.le]
  refine ht.trans ?_
  rw [← Real.log_le_log_iff (moment_pos ha q) (rpow_pos_of_pos hp _), Real.log_rpow hp]
  linarith only [h n hn θ hθ]
theorem peak_all {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ θ : Profile, Valid θ → ∀ t : ZMod (3^n),
      (3:ℝ)^n * mu θ n t ≤ (3:ℝ)^N * r^n := by
  let ε := log r / log 3
  have hp : (0:ℝ) < 3 := by norm_num
  have hp1 : (1:ℝ) < 3 := by norm_num
  have hε : 0 < ε := div_pos (Real.log_pos hr) (Real.log_pos hp1)
  have he : (3:ℝ)^ε = r := by
    rw [Real.rpow_def_of_pos hp, mul_div_cancel₀ _ (Real.log_pos hp1).ne',
        Real.exp_log (zero_lt_one.trans hr)]
  obtain ⟨N,h⟩ := peak_bound hε
  refine ⟨N,?_⟩
  intro n θ hθ t
  rcases le_total n N with hn | hn
  · exact mul_le_mul (pow_le_pow_right₀ hp1.le hn)
      (((mu_law hθ n).le_one t).trans (one_le_pow₀ hr.le)) ((mu_law hθ n).nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_left (h n hn θ hθ t) (pow_nonneg hp.le _)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hp,
      show (n:ℝ) + -((1-ε)*n) = ε*n by ring, Real.rpow_mul_natCast hp.le, he]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp1.le)
end Ternary.Syracuse.Controlled
end
-- Ternary.TiltedLetters
noncomputable section
namespace Ternary.Syracuse.Controlled
open Finset Filter Real
open scoped Topology
variable {K n : ℕ} {s : ℝ}
def normalizer (s : ℝ) (K : ℕ) : ℝ := ∑ i : Fin K, s^i.val
def geometric (s : ℝ) (K : ℕ) : Profile :=
  ⟨K,fun i => s^i.val / normalizer s K⟩
theorem normalizer_upper (h0 : 0 ≤ s) (K : ℕ) :
    normalizer s K * (1-s) ≤ 1 := by
  rw [normalizer, Fin.sum_univ_eq_sum_range (fun i => s^i),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h0 _)
end Ternary.Syracuse.Controlled
end
-- UpperTail
noncomputable section
namespace MathFind.UpperTail
open Finset Filter Real
open Ternary Ternary.Syracuse Ternary.Syracuse.Controlled
variable {k r : ℕ}
private theorem norm_ge (hk : 6 ≤ k) : 3 ≤ normalizer (37/50) k := by
  rw [normalizer, Fin.sum_univ_eq_sum_range (fun i => (37/50:ℝ)^i)]
  have h : (3:ℝ) ≤ ∑ i ∈ range 6, (37/50:ℝ)^i := by norm_num [sum_range_succ]
  exact h.trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk)
    (fun i _ _ => by positivity))
theorem profile_valid (hk : 6 ≤ k) : Valid (geometric (37/50) k) := by
  have hn := norm_ge hk
  have hn0 : 0 < normalizer (37/50) k := by linarith only [hn]
  constructor
  · constructor
    · exact fun i => div_nonneg (by positivity : 0 ≤ (37/50:ℝ)^i.val) hn0.le
    · simp only [geometric, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hn0.ne'
  · intro i
    change (37/50:ℝ)^i.val / normalizer (37/50) k ≤ _
    rw [div_le_iff₀ hn0]
    linarith only [hn, pow_le_one₀ (n := i.val) (by norm_num : (0:ℝ) ≤ 37/50)
      (by norm_num)]
  · change ∑ i : Fin k, (37/50:ℝ)^i.val / normalizer (37/50) k *
      (9/8)^(i.val+1) ≤ 3
    have he (i : Fin k) : (37/50:ℝ)^i.val / normalizer (37/50) k *
        (9/8)^(i.val+1) ≤ ((9/8)/normalizer (37/50) k) * (5/6:ℝ)^i.val := by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (37/50)*(9/8))
        (show (37/50:ℝ)*(9/8) ≤ 5/6 by norm_num) i.val
      rw [pow_succ]
      rw [mul_pow] at hp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hp
        (show 0 ≤ (9/8)/normalizer (37/50) k by positivity))
      exact le_of_eq (by ring)
    refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (5/6:ℝ)^i),
      div_mul_eq_mul_div, div_le_iff₀ hn0]
    have ht := geom_sum_mul_neg (5/6:ℝ) k
    linarith only [ht, hn, show (0:ℝ) ≤ (5/6:ℝ)^k by positivity]
private theorem gap_weight (hk : 6 ≤ k) (v : Fin r → Fin k) :
    (13/37:ℝ)^r * (37/50:ℝ)^(letters v).sum ≤ mass (geometric (37/50) k) r v := by
  have hn := norm_ge hk
  have hn0 : 0 < normalizer (37/50) k := by linarith only [hn]
  have ht := normalizer_upper (by norm_num : (0:ℝ) ≤ 37/50) k
  have hw (i : Fin k) : (13/37:ℝ)*(37/50:ℝ)^(i.val+1) ≤
      (geometric (37/50) k).prob i := by
    change _ ≤ (37/50:ℝ)^i.val / normalizer (37/50) k
    rw [le_div_iff₀ hn0, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (37/50)^i.val)]
  have hp := Finset.prod_le_prod (s := univ) (fun i _ => by positivity)
    (fun i _ => hw (v i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum] at hp
  simpa only [letters, List.sum_reverse, List.sum_ofFn, mass, ModBlock.iid] using hp
def count (k r : ℕ) (x : ZMod (3^r)) : ℕ :=
  (univ.filter (fun v : Fin r → Fin k =>
    (letters v).sum ≤ k ∧ (model k).code r v = x)).card
theorem count_le (hk : 6 ≤ k) (x : ZMod (3^r)) :
    (count k r x : ℝ) * ((13/37:ℝ)^r * (37/50:ℝ)^k) ≤
      mu (geometric (37/50) k) r x := by
  rw [count, ← nsmul_eq_mul, ← sum_const, sum_filter]
  change _ ≤ push ((model k).code r) (mass (geometric (37/50) k) r) _
  apply sum_le_sum
  intro v _
  split
  next h =>
    simp only [h.2, ite_true]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 37/50) (by norm_num) h.1)
      (by positivity)) (gap_weight hk v)
  next =>
    split
    · exact (mass_law (profile_valid hk) r).nonneg _
    · exact le_rfl
theorem likelihood (hr : 13*k ≤ 50*r) :
    (37/39:ℝ)^r * (75/74:ℝ)^k ≤ (4999/5000:ℝ)^k := by
  have h0 : (37/39:ℝ)^13 * (75/74:ℝ)^50 ≤ (4999/5000:ℝ)^50 := by norm_num
  have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 37/39) (by norm_num) hr
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 50) (by decide)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm r, ← pow_mul, Nat.mul_comm k, ← pow_mul,
      Nat.mul_comm k]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h0 k
theorem one_residue (hk : 6 ≤ k) (hr : 13*k ≤ 50*r) (x : ZMod (3^r)) :
    (count k r x : ℝ) * (3/4:ℝ)^k ≤
    3^r * mu (geometric (37/50) k) r x * (4999/5000:ℝ)^k := by
  have hp := count_le hk x
  have hq := likelihood hr
  have eq : (3/4:ℝ)^k = (3:ℝ)^r * ((13/37:ℝ)^r * (37/50:ℝ)^k) *
      ((37/39:ℝ)^r * (75/74:ℝ)^k) := by
    calc
      _ = ((3:ℝ)*(13/37)*(37/39))^r * ((37/50:ℝ)*(75/74))^k := by
        norm_num
      _ = _ := by simp only [mul_pow]; ring
  rw [eq]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hp
    (by positivity : (0:ℝ) ≤ 3^r)) hq (by positivity)
      (mul_nonneg (by positivity) ((mu_law (profile_valid hk) r).nonneg x)))
  exact le_of_eq (by ring)
theorem upper_tail :
    ∀ᶠ k : ℕ in atTop, ∀ x : (r : ℕ) → ZMod (3^r),
      (∑ r ∈ (range (k+1)).filter (fun r => 13*k ≤ 50*r),
        (count k r (x r) : ℝ) * (3/4:ℝ)^k) ≤ Real.exp (-(k:ℝ)/40000) := by
  obtain ⟨N, hN⟩ := peak_all (by norm_num : (1:ℝ) < 10001/10000)
  let b : ℝ := (10001/10000)*(4999/5000)
  have hb : 0 < b := by unfold b; positivity
  have hbe : b < Real.exp (-1/40000) := by
    refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
    unfold b
    norm_num
  have hg := Shortcut.Growth.absorb_polynomial 1 (2*(3:ℝ)^N) hb.le hbe
  filter_upwards [hg, eventually_ge_atTop 6] with k hkg hk
  intro x
  let I := (range (k+1)).filter (fun r => 13*k ≤ 50*r)
  have hin : (I.card : ℝ) ≤ 2*(k:ℝ) := by
    have hh : I.card ≤ k+1 := (card_filter_le _ _).trans (card_range _).le
    have hhk : I.card ≤ 2*k := by omega
    exact_mod_cast hhk
  have hs (r : ℕ) (hr : r ∈ I) :
      (count k r (x r) : ℝ) * (3/4:ℝ)^k ≤ (3:ℝ)^N*b^k := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    have hj : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp h1)
    have hm := hN r _ (profile_valid hk) (x r)
    have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10001/10000) hj
    refine (one_residue hk h2 (x r)).trans ?_
    unfold b
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_left hl (by positivity))) (by positivity)
  refine (sum_le_card_nsmul I _ _ hs).trans ?_
  rw [nsmul_eq_mul, show -(k:ℝ)/40000 = (k:ℝ)*(-1/40000) by ring, Real.exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right hin (by positivity : (0:ℝ) ≤ (3:ℝ)^N*b^k)).trans
    (le_trans (le_of_eq (by ring)) hkg.le)
end MathFind.UpperTail
end
-- Ord.BridgeProbability
noncomputable section
namespace MathFind.Bridge
open Real Ternary.Cover
open scoped Classical
theorem trial_eqOn (k : ℕ) {f g : Word → ℝ} (he : ∀ w, w.length=k → f w=g w) :
    trial k f = trial k g := by
  induction k generalizing f g with
  | zero => exact he [] rfl
  | succ k ih =>
    rw [trial,trial]
    congr 2
    · exact ih (fun w hw => he (false::w) (by simp [hw]))
    · exact ih (fun w hw => he (true::w) (by simp [hw]))
theorem trial_cat (a b : ℕ) (f : Word → ℝ) :
    trial (a+b) f = trial a (fun u => trial b (fun v => f (u++v))) := by
  induction a generalizing f with
  | zero => simp only [Nat.zero_add,trial,List.nil_append]
  | succ a ih =>
    rw [Nat.succ_add,trial,ih,ih]
    simp only [trial,List.cons_append]
def massTilt : ℝ := ordQ*(74/75) + ordP*(78/75)
theorem tilt_pos : 0 < massTilt := by unfold massTilt; have := ordP_pos; have := ordQ_pos; positivity
theorem tilt_le : massTilt ≤ 1 := by unfold massTilt; linarith [ord_add, ordP_le]
def density (n r : ℕ) : ℝ := (39/37:ℝ)^r * (74/75:ℝ)^n / massTilt^n
theorem density_pos (n r : ℕ) : 0 < density n r := by unfold density; have := tilt_pos; positivity
theorem density_mean (n : ℕ) : trial n (fun w => density n (ones w)) = 1 := by
  induction n with
  | zero => simp [trial,density,ones]
  | succ n ih =>
    have h0 (w : Word) : density (n+1) (ones (false::w)) =
        (74/75:ℝ) / massTilt * density n (ones w) := by
      simp only [density,ones,pow_succ]
      ring
    have h1 (w : Word) : density (n+1) (ones (true::w)) =
        (78/75:ℝ) / massTilt * density n (ones w) := by
      simp only [density,ones,pow_succ]
      ring
    rw [trial]
    simp only [h0,h1,trial_mul,ih]
    field_simp [tilt_pos.ne']
    unfold massTilt
    ring
theorem density_high {n r : ℕ} (h : 13*n ≤ 50*r) :
    1 ≤ exp (-(1/40000:ℝ)*n) * density n r := by
  have hl : (4999/5000:ℝ) ≤ exp (-(1/40000:ℝ)) :=
    le_trans (by norm_num) (Real.add_one_le_exp _)
  have hp := (MathFind.UpperTail.likelihood h).trans
    (pow_le_pow_left₀ (by norm_num) hl n)
  rw [← Real.exp_nat_mul, mul_comm (n:ℝ)] at hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (density_pos _ _).le)
  unfold density
  rw [← mul_div_assoc,mul_mul_mul_comm,← mul_pow,← mul_pow]
  norm_num
  exact (one_le_inv₀ (pow_pos tilt_pos n)).mpr (pow_le_one₀ tilt_pos.le tilt_le)
def bank (w : Word) : Plan → ℝ
  | [] => 1
  | (l,r) :: xs =>
    density (r-l) (ones (w.take r) - ones (w.take l)) * bank w xs
theorem bank_pos (w : Word) (xs : Plan) : 0 < bank w xs := by
  induction xs with
  | nil => exact zero_lt_one
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    exact mul_pos (density_pos _ _) ih
theorem bank_high {w : Word} {d H a N : ℕ} {xs : Plan} (h : Legal (bad d w) H a N xs) :
    1 ≤ exp (-(1/40000:ℝ)*covered xs) * bank w xs := by
  induction xs generalizing a with
  | nil => simp [bank,covered]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨_,_,_,⟨_,_,hh⟩,ht⟩ := h
    rw [covered,bank,Nat.cast_add,mul_add,exp_add,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le (density_high hh) (ih ht)
theorem count_window {l r : ℕ} (u v w : Word) (hl : u.length=l)
    (hr : (u++v).length=r) :
    ones (((u++v)++w).take r) - ones (((u++v)++w).take l) = ones v := by
  rw [← hr,List.take_left,List.append_assoc,← hl,List.take_left,ones_append]
  omega
theorem bank_mean {ok : ℕ → ℕ → Prop} {H a N : ℕ} {xs : Plan}
    (h : Legal ok H a N xs) (u : Word) (hu : u.length=a) :
    trial (N-a) (fun w => bank (u++w) xs) = 1 := by
  induction xs generalizing a u with
  | nil => simpa only [bank] using trial_const (N-a) 1
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal,hlr,_,_,ht⟩ := h
    have hr := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    rw [show N-a = (l-a)+((r-l)+(N-r)) by omega,trial_cat]
    have eq : trial (l-a) (fun g => trial (r-l+(N-r)) (fun w =>
        bank (u++(g++w)) ((l,r)::xs))) = trial (l-a) (fun _ => 1) := by
      apply trial_eqOn
      intro g hg
      rw [trial_cat]
      refine (trial_eqOn (r-l) (g := fun v => density (r-l) (ones v)) ?_).trans (density_mean _)
      intro v hv
      have h1 : (u++g).length=l := by rw [List.length_append]; omega
      have h2 : ((u++g)++v).length=r := by rw [List.length_append]; omega
      have he (w : Word) : bank (u++(g++(v++w))) ((l,r)::xs) =
          density (r-l) (ones v) * bank (((u++g)++v)++w) xs := by
        rw [← List.append_assoc u g,← List.append_assoc (u++g),bank,
          count_window (u++g) v w h1 h2]
      simp_rw [he]
      rw [trial_mul,ih ht _ h2,mul_one]
    exact eq.trans (trial_const (l-a) 1)
theorem probability_verified (d H N : ℕ) (ε : ℝ) :
    ListProbability d H N ε (1/40000) := by
  intro xs
  by_cases hn : ∃ w, allowed d H N ε xs w
  · obtain ⟨v,hv,_⟩ := hn
    have hm : trial N (fun w => bank w xs) = 1 := by
      simpa only [Nat.sub_zero,List.nil_append] using bank_mean hv [] rfl
    have h (w : Word) : mark (allowed d H N ε xs w) ≤
        exp (-(1/40000:ℝ)*covered xs) * bank w xs := by
      by_cases hp : allowed d H N ε xs w
      · rw [show mark (allowed d H N ε xs w) = 1 by simp [mark,hp]]
        exact bank_high hp.1
      · rw [show mark (allowed d H N ε xs w) = 0 by simp [mark,hp]]
        exact mul_nonneg (exp_pos _).le (bank_pos _ _).le
    exact (trial_mono N h).trans_eq (by rw [trial_mul,hm,mul_one])
  · have hz (w : Word) : mark (allowed d H N ε xs w) = 0 := by
      have hh : ¬allowed d H N ε xs w := fun h => hn ⟨w,h⟩
      simp [mark,hh]
    simp_rw [hz]
    rw [trial_const]
    positivity
end MathFind.Bridge
end
-- Ord.BridgeMain
noncomputable section
namespace MathFind.Bridge
open Real Ternary.Cover ApplegateLagarias
def c₀ : ℝ := 1/40000
theorem c₀_pos : 0 < c₀ := by norm_num [c₀]
variable {d : ℕ}
end MathFind.Bridge
end
-- Ord.IntervalCost
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
open scoped Classical
def probe (j : ℕ) (x : ℤ) (w : Word) : ℝ :=
  if j ≤ ones w ∧ hit j x w then (3:ℝ)^j else 0
theorem probe_nonneg (j : ℕ) (x : ℤ) (w : Word) : 0 ≤ probe j x w := by
  unfold probe
  split <;> positivity
theorem residual_target (j : ℕ) (x : ℤ) (u : Word) :
    ∃ y : ℤ, ∀ v : Word, hit j x (u++v) →
      hit (min j (ones u)) x u ∧ hit (j-ones u) y v := by
  induction u generalizing j x with
  | nil => exact ⟨x,fun v h => by simpa [ones] using h⟩
  | cons a u ih =>
    cases a with
    | false =>
      obtain ⟨y,hy⟩ := ih j (2*x)
      refine ⟨y,fun v h => ?_⟩
      rw [List.cons_append,hit_false] at h
      rw [hit_false]
      exact hy v h
    | true =>
      cases j with
      | zero => exact ⟨0,fun _ _ => by simp⟩
      | succ j =>
        obtain ⟨y,hy⟩ := ih j ((2*x-1)/3)
        refine ⟨y,fun v h => ?_⟩
        rw [List.cons_append,hit_true] at h
        obtain ⟨hl,hr⟩ := hy v h.2
        rw [ones,show min (j+1) (ones u+1) = min j (ones u)+1 by omega,
          hit_true,show j+1-(ones u+1) = j-ones u by omega]
        exact ⟨⟨h.1,hl⟩,hr⟩
theorem peel (j : ℕ) (x : ℤ) (u : Word) :
    ∃ y : ℤ, ∀ v : Word, probe j x (u++v) ≤
      probe (min j (ones u)) x u * probe (j-ones u) y v := by
  obtain ⟨y,hy⟩ := residual_target j x u
  refine ⟨y,fun v => ?_⟩
  by_cases hh : j ≤ ones (u++v) ∧ hit j x (u++v)
  · have hl := hh.1
    rw [ones_append] at hl
    obtain ⟨h1,h2⟩ := hy v hh.2
    simp only [probe,if_pos hh,if_pos (And.intro (min_le_right j (ones u)) h1),
      if_pos (And.intro (show j-ones u ≤ ones v by omega) h2)]
    rw [← pow_add,show min j (ones u)+(j-ones u)=j by omega]
  · rw [show probe j x (u++v) = 0 by simp [probe,hh]]
    exact mul_nonneg (probe_nonneg _ _ _) (probe_nonneg _ _ _)
theorem trial_mono_on (n : ℕ) {f g : Word → ℝ}
    (h : ∀ w : Word, w.length=n → f w ≤ g w) : trial n f ≤ trial n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [trial,trial]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun w hw => h (false::w) (by simp [hw]))) ordQ_pos.le)
      (mul_le_mul_of_nonneg_left (ih (fun w hw => h (true::w) (by simp [hw]))) ordP_pos.le)
def SectionBound (a b : ℕ) (F : Word → ℝ) (K : ℝ) : Prop :=
  ∀ u : Word, u.length=a → ∃ f : Word → ℝ, (∀ v, 0 ≤ f v) ∧
    (∀ v : Word, v.length=b-a → ∀ t, F ((u++v)++t) ≤ f v) ∧
    ∀ j x, trial (b-a) (fun v => f v * probe (min j (ones v)) x v) ≤ K
def Through (a N : ℕ) (F : Word → ℝ) (K : ℝ) : Prop :=
  ∀ u : Word, u.length=a → ∀ j x,
    trial (N-a) (fun v => F (u++v) * probe j x v) ≤ K
theorem through_end (N : ℕ) : Through N N (fun _ => 1) 1 := by
  intro u _ j x
  rw [Nat.sub_self,trial,one_mul]
  cases j <;> simp [probe,ones]
theorem prepend {a b N : ℕ} {F G J : Word → ℝ} {K L : ℝ}
    (hab : a ≤ b) (hbn : b ≤ N) (hl : 0 ≤ L)
    (hf : SectionBound a b F K) (hg : Through b N G L) (hn : ∀ w, 0 ≤ G w)
    (hj : ∀ w, J w ≤ F w * G w) : Through a N J (K*L) := by
  intro u hu j x
  obtain ⟨f,hp,hd,hb⟩ := hf u hu
  rw [show N-a = (b-a)+(N-b) by omega,trial_cat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb j x) hl)
  rw [mul_comm _ L,← trial_mul]
  apply trial_mono_on
  intro v hv
  have he : (u++v).length=b := by rw [List.length_append]; omega
  obtain ⟨y,hy⟩ := peel j x v
  rw [mul_comm L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg (u++v) he (j-ones v) y)
    (mul_nonneg (hp v) (probe_nonneg _ _ _)))
  rw [← trial_mul]
  apply trial_mono
  intro t
  rw [← List.append_assoc]
  have hJ := (hj ((u++v)++t)).trans (mul_le_mul_of_nonneg_right (hd v hv t) (hn _))
  refine (mul_le_mul hJ (hy t) (probe_nonneg _ _ _) (mul_nonneg (hp _) (hn _))).trans_eq ?_
  ring
theorem flag_pay (d j h : ℕ) (x : ℤ) (w : Word) :
    |flag d j h x w| ≤ probe (j+1) x w + probe j x w := by
  by_cases hh : ones (w.take (h*d)) ≤ j
  · unfold flag
    rw [if_pos hh]
    by_cases hr : j < ones w
    · have he : score j x w = probe (j+1) x w - probe j x w := by
        simp [score,probe,hr,hr.le,show j+1 ≤ ones w from hr]
      rw [he]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (probe_nonneg _ _ _),abs_of_nonneg (probe_nonneg _ _ _)])
    · simp only [score,if_neg hr,abs_zero]
      exact add_nonneg (probe_nonneg _ _ _) (probe_nonneg _ _ _)
  · rw [flag,if_neg hh,abs_zero]
    exact add_nonneg (probe_nonneg _ _ _) (probe_nonneg _ _ _)
theorem through_flag {N : ℕ} {F : Word → ℝ} {K : ℝ} (hn : ∀ w, 0 ≤ F w)
    (hf : Through 0 N F K) (d j h : ℕ) (x : ℤ) :
    trial N (fun w => F w * |flag d j h x w|) ≤ 2*K := by
  have hl (l : ℕ) : trial N (fun w => F w * probe l x w) ≤ K := by
    simpa using hf [] rfl l x
  have he (w : Word) : F w * |flag d j h x w| ≤
      F w * probe (j+1) x w + F w * probe j x w := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (flag_pay _ _ _ _ _) (hn _)
  refine (trial_mono N he).trans ?_
  rw [trial_add,two_mul]
  exact add_le_add (hl _) (hl _)
end MathFind.Bridge
end
-- Ord.IntervalMain
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover ApplegateLagarias
open scoped Classical
def gapWeight (d H a b : ℕ) (ε A : ℝ) (w : Word) :=
  exp (-A * (S (bad d w) ε H a b : ℝ))
def paidLayout (d H J a N : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :=
  mark (Legal (bad d w) J a N xs) *
    exp (-A * (((gaps a N xs).map fun g => S (bad d w) ε H g.1 g.2).sum : ℕ))
theorem paid_nonneg (d H J a N : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :
    0 ≤ paidLayout d H J a N ε A xs w :=
  mul_nonneg (mark_nonneg _) (exp_pos _).le
theorem layout_step (d H J a N l r : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :
    paidLayout d H J a N ε A ((l,r)::xs) w ≤
      gapWeight d H a l ε A w *
        (mark (bad d w l r)*paidLayout d H J r N ε A xs w) := by
  by_cases he : Legal (bad d w) J a N ((l,r)::xs)
  · have hb := he.2.2.2.1
    have ht := he.2.2.2.2
    unfold paidLayout gapWeight
    simp only [mark,he,hb,ht,ite_true,one_mul,gaps,List.map_cons,List.sum_cons,
      Nat.cast_add,mul_add,exp_add]
    exact le_rfl
  · rw [show paidLayout d H J a N ε A ((l,r)::xs) w = 0 by simp [paidLayout,mark,he]]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (mark_nonneg _) (paid_nonneg _ _ _ _ _ _ _ _ _))
def GapSections (d H : ℕ) (ε A K : ℝ) : Prop :=
  ∀ a b, a ≤ b → d ∣ a → d ∣ b → SectionBound a b (gapWeight d H a b ε A) K
def HighSections (d J : ℕ) : Prop :=
  ∀ a b, a < b → d ∣ a → d ∣ b → J ≤ b-a →
    SectionBound a b (fun w => mark (bad d w a b)) (exp (-c₀*(b-a:ℕ)))
theorem through_layout {d H J a N : ℕ} {K ε A : ℝ} {xs : Plan} {v : Word}
    (hk : 0 < K) (hg : GapSections d H ε A K) (hb : HighSections d J)
    (ha : d ∣ a) (hN : d ∣ N) (hw : Legal (bad d v) J a N xs) :
    Through a N (paidLayout d H J a N ε A xs) (exp (-c₀*covered xs)*K^(xs.length+1)) := by
  induction xs generalizing a with
  | nil =>
    have ht : a ≤ N := hw
    have hprice : exp (-c₀*(covered []:ℝ))*K^(([] : Plan).length+1) = K*1 := by
      simp [covered]
    rw [hprice]
    apply prepend ht le_rfl zero_le_one (hg a N ht ha hN) (through_end N)
      (fun _ => zero_le_one)
    intro w
    simp [paidLayout,mark,Legal,ht,gaps,gapWeight]
  | cons y xs ih =>
    obtain ⟨l,r⟩ := y
    obtain ⟨hal,hlr,hlen,⟨hl,hr,_⟩,ht⟩ := hw
    have hrn := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    have htail := ih hr ht
    have hseg := prepend hlr.le hrn (by positivity) (hb l r hlr hl hr hlen) htail
      (fun w => paid_nonneg _ _ _ _ _ _ _ _ w)
      (J := fun w => mark (bad d w l r)*paidLayout d H J r N ε A xs w) (fun _ => le_rfl)
    have hstep := prepend hal (hlr.le.trans hrn) (by positivity)
      (hg a l hal ha hl) hseg (fun w => mul_nonneg (mark_nonneg _) (paid_nonneg _ _ _ _ _ _ _ _ w))
      (layout_step d H J a N l r ε A xs)
    have he : exp (-c₀*(covered ((l,r)::xs):ℝ))*K^(((l,r)::xs).length+1) =
        K*(exp (-c₀*(r-l:ℕ))*(exp (-c₀*covered xs)*K^(xs.length+1))) := by
      rw [covered,Nat.cast_add,mul_add,exp_add,List.length_cons,pow_succ K (xs.length+1)]
      ring
    rw [he]
    exact hstep
theorem separated_of_sections {d H J j h : ℕ} {x : ℤ} {K ε A : ℝ} {xs : Plan}
    (hk : 0 < K) (hg : GapSections d H ε A K) (hb : HighSections d J)
    (hw : ∃ w, allowed d J ((h+1)*d) ε xs w) :
    trial ((h+1)*d) (separatedCost d j h x H J ε A xs) ≤
        2*exp (-c₀*covered xs)*K^(xs.length+1) := by
  obtain ⟨v,hv,_⟩ := hw
  have hp := through_layout hk hg hb (dvd_zero d) (dvd_mul_left d (h+1)) hv
  rw [mul_assoc]
  refine le_trans ?_ (through_flag (paid_nonneg _ _ _ _ _ _ _ _) hp d j h x)
  apply trial_mono
  intro w
  unfold separatedCost paidLayout gapMass
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_cases ht : allowed d J ((h+1)*d) ε xs w
  · simp [mark,ht,ht.1]
  · rw [show mark (allowed d J ((h+1)*d) ε xs w) = 0 by simp [mark,ht]]
    exact mark_nonneg _
end MathFind.Bridge
end
-- Ord.ResetVisible
noncomputable section
namespace MathFind.Bridge
open Ternary.Cover
def visible (d N : ℕ) (u v : Word) : Prop :=
  ∀ i : ℕ, i ≤ N → d ∣ i → ones (u.take i) = ones (v.take i)
variable {d N M a H : ℕ} {u v : Word}
theorem visible_symm (h : visible d N u v) : visible d N v u :=
  fun i hi hdi => (h i hi hdi).symm
theorem visible_ones (h : visible d N u v) (hu : u.length = N)
    (hv : v.length = N) (hd : d ∣ N) : ones u = ones v := by
  simpa only [← hu,List.take_length,show v.take u.length = v by rw [hu,← hv,List.take_length]]
    using h N le_rfl hd
theorem visible_append (h : visible d N u v) (hu : u.length = N)
    (hv : v.length = N) (hd : d ∣ N) (t : Word) (M : ℕ) :
    visible d M (u++t) (v++t) := by
  intro i _ hdi
  by_cases hi : i ≤ N
  · rw [List.take_append_of_le_length (show i ≤ u.length by omega),
        List.take_append_of_le_length (show i ≤ v.length by omega)]
    exact h i hi hdi
  · rw [List.take_append,List.take_append (l₁ := v),
      List.take_of_length_le (show u.length ≤ i by omega),
      List.take_of_length_le (show v.length ≤ i by omega),
      ones_append,ones_append,visible_ones h hu hv hd,hu,hv]
theorem bad_visible (h : visible d N u v) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ N) :
    bad d u l r ↔ bad d v l r := by
  simp only [bad,high]
  constructor
  · rintro ⟨hl,hd,hb⟩
    refine ⟨hl,hd,?_⟩
    rwa [← h r hr hd,← h l (hlr.trans hr) hl]
  · rintro ⟨hl,hd,hb⟩
    refine ⟨hl,hd,?_⟩
    rwa [h r hr hd,h l (hlr.trans hr) hl]
theorem legal_visible (h : visible d N u v) {xs : Plan} (hu : Legal (bad d u) H a N xs) :
    Legal (bad d v) H a N xs := by
  induction xs generalizing a with
  | nil => exact hu
  | cons y xs ih =>
    obtain ⟨l,r⟩ := y
    obtain ⟨ha,hl,hs,hb,ht⟩ := hu
    have hr := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    exact ⟨ha,hl,hs,(bad_visible h hl.le hr).mp hb,ih ht⟩
theorem cover_visible_le (h : visible d N u v) (H : ℕ) (ε : ℝ) :
    cover d H N ε u ≤ cover d H N ε v := by
  obtain ⟨xs,⟨hl,hp⟩,he⟩ := best_attained (bad d u) logSegment logGap ε H (Nat.zero_le N)
  unfold cover S
  apply Nat.cast_le.mpr
  rw [← he]
  exact le_best ⟨legal_visible h hl,hp⟩
theorem cover_visible (h : visible d N u v) (H : ℕ) (ε : ℝ) :
    cover d H N ε u = cover d H N ε v :=
  le_antisymm (cover_visible_le h H ε) (cover_visible_le (visible_symm h) H ε)
theorem closeEvent_visible (h : visible d N u v) (H : ℕ → ℕ) (L : ℕ) (ε δ z : ℝ) :
    closeEvent d N H L ε δ z u ↔ closeEvent d N H L ε δ z v := by
  have he : (fun i => cover d (H i) N ε u) = (fun i => cover d (H i) N ε v) :=
    funext fun i => cover_visible h (H i) ε
  unfold closeEvent
  rw [he]
end MathFind.Bridge
end
-- Ord.VisibleBound
noncomputable section
namespace MathFind.Bridge
open Finset Real
open scoped Classical
def VisibleBound (d H₀ : ℕ) (ε σ F C : ℝ) : Prop :=
  ∀ H, H₀ ≤ H →
    ∃ U : ℕ × ℕ → ℝ, Summable U ∧ (∀ p, 0 ≤ U p) ∧
    ∀ j h : ℕ, ∀ x : ℤ, ∀ z : Word → ℝ,
      (∀ w : Word, w.length = (h+1)*d → |z w| ≤ 1) →
      (∀ u v : Word, u.length = (h+1)*d → v.length = (h+1)*d →
        visible d ((h+1)*d) u v → z u = z v) →
      ∃ bins : Finset ℕ, (∀ m ∈ bins, (sizeLog d (j-1) h)^2 ≤ C*m) ∧
        |trial ((h+1)*d) (fun w => z w * flag d j h x w)| ≤
          U (j,h) + ∑ m ∈ bins, exp (F*m) * trial ((h+1)*d)
            (fun w => |z w| * mark (σ*m ≤ cover d H ((h+1)*d) ε w))
end MathFind.Bridge
end
-- Ord.RawCharge
noncomputable section
namespace MathFind.Raw
open Finset Real
def slope : ℝ := log (4/3) / 2000
variable {d n H t r : ℕ}
end MathFind.Raw
end
-- Ord.RawPureBound
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge Finset Real
open scoped Classical
variable {d n t T : ℕ}
structure Tiny (d T : ℕ) : Prop where
  wide : 1024 ≤ d
  pos : 0 < T
  log : Real.log (T:ℝ) ≤ (d:ℝ)/64
end MathFind.Raw
end
-- Ord.RawPotential
noncomputable section
namespace MathFind.Raw
open Real
variable {d t n r : ℕ}
def coeff (d : ℕ) : ℝ := 2*((10+5*(d:ℝ))+1)
theorem coeff_ge (d : ℕ) : 12 ≤ coeff d := by unfold coeff; linarith only [Nat.cast_nonneg (α:=ℝ) d]
end MathFind.Raw
end
-- Ord.RawLength
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge Real
variable {m d n : ℕ}
def coefficient (d : ℕ) : ℝ := 3*(4+coeff d + log (8+(d:ℝ))^2)
theorem coefficient_pos (d : ℕ) : 0 < coefficient d := by
  unfold coefficient
  linarith only [coeff_ge d,sq_nonneg (log (8+(d:ℝ)))]
end MathFind.Raw
end
-- Ord.RawSettings
noncomputable section
namespace MathFind.Raw
open Real
def reserve : ℝ := 1/262144
def threshold (k : ℕ) := 2^(64*2^k)
structure Settings (d k : ℕ) : Prop where
  tiny : Tiny d (threshold k)
  exactFour : 4 ∣ d
  entropy : log (d+1:ℝ) ≤ slope*d
  fitsScale : d ≤ 2^(2^k)
  error : 48*33280/(2:ℝ)^k ≤ reserve/8
variable {d k : ℕ}
theorem Settings.pos (h : Settings d k) : 0 < d :=
  lt_of_lt_of_le (by decide) h.tiny.wide
theorem entropy_large : log (((2^60:ℕ):ℝ)+1) ≤ slope*((2^60:ℕ):ℝ) := by
  have ht := log_le_log (by positivity : (0:ℝ)< ((2^60:ℕ):ℝ)+1)
    (by norm_num : ((2^60:ℕ):ℝ)+1 ≤ 2^61)
  rw [log_pow] at ht
  have hs : 1/4 ≤ log (4/3) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(4/3)⁻¹)
    rw [log_inv] at hh
    linarith only [hh]
  unfold slope
  norm_num at ht ⊢
  linarith only [ht,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
theorem threshold_log (k : ℕ) :
    log (threshold k:ℝ) ≤ 64*(2:ℝ)^k := by
  unfold threshold
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  push_cast
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
theorem settings_of (d k : ℕ) (hd : 1024 ≤ d) (h₁ : 64*(2:ℝ)^k ≤ d/64)
    (h₂ : 4 ∣ d) (h₃ : log (d+1:ℝ) ≤ slope*d) (h₄ : d ≤ 2^(2^k))
    (h₅ : 48*33280/(2:ℝ)^k ≤ reserve/8) : Settings d k :=
  ⟨⟨hd,pow_pos (by decide : 0 < (2:ℕ)) _,(threshold_log k).trans h₁⟩,
    h₂,h₃,h₄,h₅⟩
theorem settings_scaled (k a : ℕ) (ha : 10 ≤ a) (hb : a ≤ 2^k)
    (h₁ : 64*(2:ℝ)^k ≤ ((2^a:ℕ):ℝ)/64) (h₃ : log (((2^a:ℕ):ℝ)+1) ≤ slope*((2^a:ℕ):ℝ))
    (h₅ : 48*33280/(2:ℝ)^k ≤ reserve/8) : Settings (2^a) k :=
  settings_of _ _ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ha) h₁
    (pow_dvd_pow 2 (by omega : 2 ≤ a)) h₃ (pow_le_pow_right₀ (by decide) hb) h₅
end MathFind.Raw
end
-- Ord.RawDescribe
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge Finset Real
open scoped Classical
variable {m d t n : ℕ} {x y : ℝ}
def multiplier (d : ℕ) : ℝ := 40+4*d
end MathFind.Raw
end
-- Ord.Clipped
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
open scoped Classical
theorem clipped_next (j : ℕ) (x : ℤ) (w : Word) :
    probe (min (j+1) (ones w)) x w - probe (min j (ones w)) x w =
    score j x w := by
  by_cases hj : j < ones w
  · rw [min_eq_left (show j+1 ≤ ones w from hj),min_eq_left hj.le]
    simp [score,probe,hj,hj.le,show j+1 ≤ ones w from hj]
  · rw [min_eq_right (show ones w ≤ j+1 by omega),min_eq_right (not_lt.mp hj)]
    simp [score,hj]
theorem clipped_sum (j : ℕ) (x : ℤ) (w : Word) :
    probe (min j (ones w)) x w = 1 + ∑ i ∈ range j, score i x w := by
  have h := sum_range_sub (fun i => probe (min i (ones w)) x w) j
  simp_rw [clipped_next] at h
  have h0 : probe (min 0 (ones w)) x w = 1 := by simp [probe]
  rw [h0] at h
  linarith only [h]
theorem score_after_stop {i n : ℕ} {w : Word} (x : ℤ) (ht : i < ones (w.take n)) :
    score i x w = score i x (w.take n) := by
  have h := score_append i x (w.take n) (w.drop n) ht
  rwa [List.take_append_drop] at h
theorem flag_diff (d i h : ℕ) (x : ℤ) (w : Word) :
    flag d i h x (w.take ((h+1)*d)) =
    score i x (w.take ((h+1)*d)) - score i x (w.take (h*d)) := by
  have hle : h*d ≤ (h+1)*d := Nat.mul_le_mul_right _ (by omega)
  have ht : (w.take ((h+1)*d)).take (h*d) = w.take (h*d) := by
    rw [List.take_take,min_eq_left hle]
  unfold flag
  rw [ht]
  by_cases hz : ones (w.take (h*d)) ≤ i
  · rw [if_pos hz]
    have h0 : score i x (w.take (h*d)) = 0 := by simp [score,not_lt.mpr hz]
    rw [h0,sub_zero]
  · rw [if_neg hz]
    have h1 := score_after_stop (w := w.take ((h+1)*d)) (i := i) (n := h*d)
      x (by rw [ht];omega)
    rw [ht] at h1
    rw [h1,sub_self]
theorem score_blocks (d i n : ℕ) (x : ℤ) (w : Word) (hw : w.length = n*d) :
    score i x w =
      ∑ h ∈ range n, flag d i h x (w.take ((h+1)*d)) := by
  simp_rw [flag_diff]
  rw [sum_range_sub (fun h => score i x (w.take (h*d))) n]
  have ht : w.take (n*d) = w := List.take_of_length_le hw.le
  rw [ht,zero_mul,List.take_zero]
  simp [score,ones]
def onPrefix (N m : ℕ) (f : Word → ℝ) (u : Word) :=
  trial (N-m) (fun v => f (u++v))
theorem factor_prefix {m N : ℕ} (hm : m ≤ N) (f g : Word → ℝ) :
    trial N (fun w => f w * g (w.take m)) =
      trial m (fun u => onPrefix N m f u * g u) := by
  have h := trial_cat m (N-m) (fun w => f w * g (w.take m))
  rw [Nat.add_sub_of_le hm] at h
  rw [h]
  apply trial_eqOn
  intro u hu
  have h0 (v : Word) : (u++v).take m = u := by rw [← hu,List.take_left]
  have he (v : Word) : f (u++v)*g ((u++v).take m) = g u*f (u++v) := by
    rw [h0,mul_comm]
  simp_rw [he]
  rw [trial_mul,mul_comm]
  rfl
def blockTerm (d n i h : ℕ) (x : ℤ) (f : Word → ℝ) : ℝ :=
  trial ((h+1)*d) (fun u => onPrefix (n*d) ((h+1)*d) f u * flag d i h x u)
theorem clipped_identity (d n j : ℕ) (x : ℤ) (f : Word → ℝ) :
    trial (n*d) (fun w => f w * probe (min j (ones w)) x w) =
      trial (n*d) f + ∑ i ∈ range j, ∑ h ∈ range n, blockTerm d n i h x f := by
  let B := fun i h (w : Word) => f w * flag d i h x (w.take ((h+1)*d))
  have he (w : Word) (hw : w.length = n*d) :
      f w * probe (min j (ones w)) x w =
        f w + ∑ i ∈ range j, ∑ h ∈ range n, B i h w := by
    rw [clipped_sum,mul_add,mul_one,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [score_blocks d i n x w hw,mul_sum]
  rw [trial_eqOn _ he,trial_add,trial_sum _ _ (fun i w => ∑ h ∈ range n, B i h w)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [trial_sum _ _ (B i)]
  apply sum_congr rfl
  intro h hh
  exact factor_prefix (Nat.mul_le_mul_right d (show h+1 ≤ n from mem_range.mp hh))
    f (flag d i h x)
theorem clipped_bound {d n : ℕ} {f : Word → ℝ} {E : ℕ × ℕ → ℝ}
    (hf : ∀ w, f w ≤ 1) (he : Summable E) (hn : ∀ p, 0 ≤ E p)
    (hb : ∀ i h, h < n → ∀ x : ℤ, |blockTerm d n i h x f| ≤ E (i,h))
    (j : ℕ) (x : ℤ) :
    trial (n*d) (fun w => f w * probe (min j (ones w)) x w) ≤ 1 + ∑' p, E p := by
  rw [clipped_identity,he.tsum_prod]
  apply add_le_add
  · exact (trial_mono (n*d) (g := fun _ => 1) hf).trans_eq (trial_const _ _)
  · refine le_trans ?_ (he.prod.sum_le_tsum (range j)
      (fun i _ => tsum_nonneg (fun h => hn (i,h))))
    apply sum_le_sum
    intro i _
    refine le_trans ?_ ((he.prod_factor i).sum_le_tsum (range n) (fun h _ => hn (i,h)))
    exact sum_le_sum fun h hh => (le_abs_self _).trans (hb i h (mem_range.mp hh) x)
end MathFind.Bridge
end
-- Ord.GapSelector
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
open scoped Classical
def penalty (d H N : ℕ) (ε A : ℝ) (w : Word) :=
  exp (-A * cover d H N ε w)
theorem penalty_unit {A : ℝ} (ha : 0 ≤ A) (d H N : ℕ) (ε : ℝ) (w : Word) :
    penalty d H N ε A w ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _)
theorem penalty_prefix {A : ℝ} {m N : ℕ} {u : Word} (ha : 0 ≤ A)
    (hm : m ≤ N) (hu : u.length = m) (d H : ℕ) (ε : ℝ) (v : Word) :
    penalty d H N ε A (u++v) ≤ penalty d H m ε A u := by
  have hv : visible d m u (u++v) := by
    intro i hi _
    exact congrArg ones (List.take_append_of_le_length
      (show i ≤ u.length by omega) (l₂ := v)).symm
  unfold penalty
  rw [cover_visible hv H ε]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
  exact Nat.cast_le.mpr (best_mono (bad d (u++v)) logSegment logGap ε le_rfl
    (Nat.zero_le m) hm)
theorem selector_le {A : ℝ} {m N : ℕ} {u : Word} (ha : 0 ≤ A)
    (hm : m ≤ N) (hu : u.length=m) (d H : ℕ) (ε : ℝ) :
    |onPrefix N m (penalty d H N ε A) u| ≤ penalty d H m ε A u := by
  unfold onPrefix
  refine (trial_abs _ _).trans ?_
  refine le_trans ?_ (trial_const (N-m) (penalty d H m ε A u)).le
  apply trial_mono
  intro v
  rw [abs_of_pos (show 0 < penalty d H N ε A (u++v) from exp_pos _)]
  exact penalty_prefix ha hm hu d H ε v
theorem selector_visible {d m : ℕ} {u v : Word} (hd : d ∣ m)
    (hu : u.length=m) (hv : v.length=m) (he : visible d m u v)
    (N H : ℕ) (ε A : ℝ) :
    onPrefix N m (penalty d H N ε A) u = onPrefix N m (penalty d H N ε A) v := by
  unfold onPrefix
  apply congrArg (trial _)
  funext t
  unfold penalty
  rw [cover_visible (visible_append he hu hv hd t N) H ε]
theorem tilted_bin {d N H : ℕ} {ε A σ F : ℝ} {z : Word → ℝ}
    (ha : 0 ≤ A) (hF : F+1 ≤ A*σ)
    (hs : ∀ w : Word, w.length=N → |z w| ≤ penalty d H N ε A w)
    (m : ℕ) :
    exp (F*m) * trial N (fun w => |z w| * mark (σ*m ≤ cover d H N ε w)) ≤
      2 * exp (-(m:ℝ)) := by
  have havg : trial N (fun w => |z w| * mark (σ*m ≤ cover d H N ε w)) ≤
      exp (-A*(σ*m)) := by
    refine le_trans ?_ (trial_const N (exp (-A*(σ*m)))).le
    apply trial_mono_on
    intro w hw
    unfold mark
    split
    next h =>
      rw [mul_one]
      exact (hs w hw).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha)))
    next => rw [mul_zero]; exact (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left havg (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg (α := ℝ) m)]
def shifted (d : ℕ) (c : ℝ) (p : ℕ × ℕ) :=
  decay d c (p.1-1,p.2)
theorem shifted_summable {d : ℕ} {c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    Summable (shifted d c) := by
  have hs := decay_summable hd hc
  have hn : 0 ≤ shifted d c := fun p => (exp_pos _).le
  rw [summable_prod_of_nonneg hn]
  constructor
  · exact fun i => hs.prod_factor (i-1)
  · apply (summable_nat_add_iff 1).mp
    simpa only [shifted,Nat.add_sub_cancel] using hs.prod
theorem geoCost_pos : 0 < geoCost := by
  have h := exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)/2 < 0)
  unfold geoCost
  exact mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr h))
theorem weighted_array {d H₀ H : ℕ} {ε σ F C A : ℝ}
    (hd : 0 < d) (hc : 0 < C) (ha : 0 ≤ A) (hF : F+1 ≤ A*σ)
    (hb : VisibleBound d H₀ ε σ F C) (hh : H₀ ≤ H) :
    ∃ E : ℕ × ℕ → ℝ, Summable E ∧ (∀ p, 0 ≤ E p) ∧
      ∀ n i h : ℕ, h < n → ∀ x : ℤ,
        |blockTerm d n i h x (penalty d H (n*d) ε A)| ≤ E (i,h) := by
  obtain ⟨U,hs,hn,hu⟩ := hb H hh
  let c := 1/(2*C)
  have hp : 0 < c := by unfold c; positivity
  refine ⟨fun p => U p + geoCost * shifted d c p,
    hs.add ((shifted_summable hd hp).mul_left geoCost),
    fun p => add_nonneg (hn _) (mul_nonneg geoCost_pos.le (exp_pos _).le),?_⟩
  intro n i h ht x
  have hl : (h+1)*d ≤ n*d := Nat.mul_le_mul_right d ht
  let z := onPrefix (n*d) ((h+1)*d) (penalty d H (n*d) ε A)
  have hz (w : Word) (hw : w.length=(h+1)*d) : |z w| ≤ penalty d H ((h+1)*d) ε A w :=
    selector_le ha hl hw d H ε
  obtain ⟨bins,hsize,hbound⟩ := hu i h x z
    (fun w hw => (hz w hw).trans (penalty_unit ha _ _ _ _ _))
    (fun _ _ he hf hv => selector_visible (dvd_mul_left _ _) he hf hv _ _ _ _)
  refine hbound.trans (add_le_add_right ?_ _)
  exact (sum_le_sum fun m _ => tilted_bin ha hF hz m).trans (bins_decay bins hc hsize)
theorem local_gap {d H₀ H : ℕ} {ε σ F C A : ℝ}
    (hd : 0 < d) (hc : 0 < C) (ha : 0 ≤ A) (hF : F+1 ≤ A*σ)
    (hb : VisibleBound d H₀ ε σ F C) (hh : H₀ ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, d ∣ N → ∀ j : ℕ, ∀ x : ℤ,
      trial N (fun w => exp (-A*cover d H N ε w)*probe (min j (ones w)) x w) ≤ K := by
  obtain ⟨E,he,hn,ht⟩ := weighted_array hd hc ha hF hb hh
  refine ⟨1+∑' p, E p,add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hn),?_⟩
  intro N hN j x
  obtain ⟨n,rfl⟩ := hN
  rw [Nat.mul_comm d n]
  exact clipped_bound (penalty_unit ha _ _ _ _ ) he hn (ht n) j x
end MathFind.Bridge
end
-- Ord.ResetGap
noncomputable section
namespace MathFind.Bridge
open Real Ternary.Cover
theorem transport_plan {ok ok' : ℕ → ℕ → Prop} {a b s H : ℕ} {xs : Plan}
    (f : ℕ → ℕ) (hsa : s ≤ a)
    (hlen : ∀ l r, s ≤ l → l ≤ r → r ≤ b → f l ≤ f r ∧ f r - f l = r-l)
    (hpred : ∀ l r, s ≤ l → l < r → r ≤ b → ok l r → ok' (f l) (f r))
    (h : Legal ok H a b xs) :
    ∃ ys, Legal ok' H (f a) (f b) ys ∧ covered ys = covered xs ∧
      price logSegment logGap (f a) ys = price logSegment logGap a xs := by
  induction xs generalizing a with
  | nil => exact ⟨[],(hlen a b hsa h le_rfl).1,rfl,rfl⟩
  | cons y xs ih =>
    obtain ⟨l,r⟩ := y
    obtain ⟨hal,hlr,hs,hb,ht⟩ := h
    have hsl := hsa.trans hal
    have hrb := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    obtain ⟨hfl,hgap⟩ := hlen a l hsa hal (hlr.le.trans hrb)
    have hseg := (hlen l r hsl hlr.le hrb).2
    have hOK := hpred l r hsl hlr hrb hb
    obtain ⟨ys,hv,hcov,hpr⟩ := ih (hsl.trans hlr.le) ht
    refine ⟨(f l,f r)::ys,⟨hfl,by omega,by omega,hOK,hv⟩,?_,?_⟩
    · rw [covered,covered,hseg,hcov]
    · rw [price,price,hgap,hseg,hpr]
theorem transport_cover_le {ok ok' : ℕ → ℕ → Prop} {a b H : ℕ} {ε : ℝ}
    (f : ℕ → ℕ) (hab : a ≤ b)
    (hlen : ∀ l r, a ≤ l → l ≤ r → r ≤ b → f l ≤ f r ∧ f r - f l = r-l)
    (hpred : ∀ l r, a ≤ l → l < r → r ≤ b → ok l r → ok' (f l) (f r)) :
    S ok ε H a b ≤ S ok' ε H (f a) (f b) := by
  obtain ⟨xs,⟨hl,hp⟩,he⟩ := best_attained ok logSegment logGap ε H hab
  obtain ⟨ys,hv,hcov,hpr⟩ := transport_plan f le_rfl hlen hpred hl
  unfold S
  rw [← he, ← hcov]
  exact le_best ⟨hv,by rwa [hpr,hcov]⟩
theorem rebase_cover {ok ok' : ℕ → ℕ → Prop} {a n : ℕ}
    (h : ∀ l r, l < r → r ≤ n → (ok l r ↔ ok' (a+l) (a+r))) (H : ℕ) (ε : ℝ) :
    S ok ε H 0 n = S ok' ε H a (a+n) := by
  apply le_antisymm
  · have hl := transport_cover_le (ok := ok) (ok' := ok') (H := H) (ε := ε)
      (fun i => a+i) (Nat.zero_le n) (fun _ _ _ _ _ => by omega)
      (fun l r _ hlr hr => (h l r hlr hr).mp)
    simpa only [Nat.add_zero] using hl
  · have hp (l r : ℕ) (hl : a ≤ l) (hlr : l < r) (hr : r ≤ a+n) :
        ok' l r → ok (l-a) (r-a) := by
      have he := h (l-a) (r-a) (by omega) (by omega)
      rw [Nat.add_sub_of_le hl,Nat.add_sub_of_le (hl.trans hlr.le)] at he
      exact he.mpr
    have hr := transport_cover_le (ok := ok') (ok' := ok) (H := H) (ε := ε)
      (fun i => i-a) (Nat.le_add_right a n) (fun _ _ _ _ _ => by omega) hp
    simpa only [Nat.sub_self,Nat.add_sub_cancel_left] using hr
theorem count_inside {a i : ℕ} {u v : Word} (hu : u.length = a)
    (hi : i ≤ v.length) (t : Word) :
    ones (((u++v)++t).take (a+i)) = ones u + ones (v.take i) := by
  rw [List.take_append_of_le_length (show a+i ≤ (u++v).length by
          rw [List.length_append,hu]; omega),
    List.take_append,List.take_of_length_le (show u.length ≤ a+i by omega),
    hu,Nat.add_sub_cancel_left,ones_append]
theorem bad_inside {d a l r : ℕ} {u v : Word} (ha : d ∣ a) (hu : u.length = a)
    (hlr : l < r) (hr : r ≤ v.length) (t : Word) :
    bad d v l r ↔ bad d ((u++v)++t) (a+l) (a+r) := by
  simp only [bad,high,Nat.dvd_add_right ha,count_inside hu hr t,
    count_inside hu (hlr.le.trans hr) t,Nat.add_sub_add_left]
theorem gapWeight_reset {d a b : ℕ} {u v : Word}
    (hab : a ≤ b) (ha : d ∣ a) (hu : u.length = a) (hv : v.length = b-a)
    (t : Word) (H : ℕ) (ε A : ℝ) :
    gapWeight d H a b ε A ((u++v)++t) = exp (-A*cover d H (b-a) ε v) := by
  have he := rebase_cover (ok := bad d v) (ok' := bad d ((u++v)++t)) (a := a)
    (n := b-a) (fun _ _ hlr hr => bad_inside ha hu hlr (hr.trans hv.ge) t) H ε
  rw [Nat.add_sub_of_le hab] at he
  unfold gapWeight cover
  rw [he]
theorem gapSections_local {d H : ℕ} {ε A K : ℝ}
    (hl : ∀ N : ℕ, d ∣ N → ∀ (j : ℕ) (x : ℤ),
       trial N (fun w => exp (-A*cover d H N ε w)*probe (min j (ones w)) x w) ≤ K) :
    GapSections d H ε A K := by
  intro a b hab ha hb u hu
  refine ⟨fun v => exp (-A*cover d H (b-a) ε v),fun _ => (exp_pos _).le,?_,
    hl (b-a) (Nat.dvd_sub hb ha)⟩
  intro v hv t
  exact (gapWeight_reset hab ha hu hv t H ε A).le
end MathFind.Bridge
end
-- Ord.Joined
noncomputable section
namespace MathFind.Bridge
open Real ApplegateLagarias
theorem gaps_of_visible {d H₀ : ℕ} {ε σ F C A : ℝ}
    (hd : 0 < d) (hc : 0 < C) (ha : 0 < A) (hF : F+1 ≤ A*σ)
    (hv : VisibleBound d H₀ ε σ F C) :
    ∃ K : ℕ → ℝ, (∀ H, 0 < K H) ∧ ∀ H ≥ H₀, GapSections d H ε A (K H) := by
  have he (H : ℕ) : ∃ K : ℝ, 0 < K ∧ (H₀ ≤ H → GapSections d H ε A K) := by
    by_cases hh : H₀ ≤ H
    · obtain ⟨K,hk,ht⟩ := local_gap hd hc ha.le hF hv hh
      exact ⟨K,hk,fun _ => gapSections_local ht⟩
    · exact ⟨1,zero_lt_one,fun h => False.elim (hh h)⟩
  exact ⟨fun i => (he i).choose,fun i => (he i).choose_spec.1,
    fun i => (he i).choose_spec.2⟩
end MathFind.Bridge
end
-- Ord.HighCode
noncomputable section
namespace MathFind.Bridge.High
open Ternary.Words Ternary.Shortcut Ternary.Syracuse Finset
open scoped Classical
def encode (w : Word) : List ℕ :=
  w.reverseRecOn [] (fun u b g =>
    if b then (u.length+1-g.sum)::g else g)
theorem encode_nil : encode [] = [] := by
  simp only [encode,List.reverseRecOn_nil]
theorem encode_zero (w : Word) : encode (w++[false]) = encode w := by
  simp [encode]
theorem encode_one (w : Word) :
    encode (w++[true]) = (w.length+1-(encode w).sum)::encode w := by
  simp [encode]
theorem encode_ok (w : Word) :
    Valid (encode w) ∧ (encode w).sum ≤ w.length ∧ (encode w).length = ones w := by
  induction w using List.reverseRecOn with
  | nil => simp [encode_nil,Valid,ones]
  | append_singleton u b ih =>
    obtain ⟨hv,hs,hl⟩ := ih
    cases b with
    | false =>
      rw [encode_zero, ones_append, List.length_append]
      simp only [List.length_singleton,ones,add_zero]
      exact ⟨hv,by omega,hl⟩
    | true =>
      rw [encode_one,ones_append,List.length_append,valid_cons,List.sum_cons,List.length_cons]
      simp only [List.length_cons,ones,hl]
      exact ⟨⟨by omega,hv⟩,by omega,trivial⟩
theorem ones_le_length (w : Word) : ones w ≤ w.length := by
  obtain ⟨hv,hs,hl⟩ := encode_ok w
  rw [← hl]
  exact (length_le hv).trans hs
theorem numeral_snoc (w : Word) (b : Bool) :
    numerator (w++[b]) = 2*numerator w + if b then (3:ℤ)^ones w else 0 := by
  induction w with
  | nil => cases b <;> simp [numerator,ones]
  | cons a w ih =>
    cases a with
    | false => simpa only [List.cons_append,numerator,ones] using ih
    | true =>
      cases b <;>
        simp only [List.cons_append,numerator,ones,List.length_append,List.length_singleton,
          ih,pow_succ,Bool.false_eq_true,ite_false,ite_true] <;> ring
theorem numerator_gap (w : Word) :
    numerator w = (2:ℤ)^(w.length-(encode w).sum) * (num (encode w) : ℤ) := by
  induction w using List.reverseRecOn with
  | nil => simp [numerator,encode_nil]
  | append_singleton w b ih =>
    obtain ⟨_,hs,hl⟩ := encode_ok w
    have hu : w.length+1-(encode w).sum=w.length-(encode w).sum+1 := by omega
    cases b with
    | false =>
      rw [numeral_snoc,encode_zero,List.length_append,List.length_singleton,ih,hu,pow_succ]
      simp
      ring
    | true =>
      rw [numeral_snoc,encode_one,List.length_append,List.length_singleton,ih,
        List.sum_cons,show w.length+1-(encode w).sum + (encode w).sum = w.length+1 by omega,
        Nat.sub_self,num_cons,hu,hl]
      simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
        pow_zero,one_mul,pow_succ,ite_true]
      ring
theorem hit_iff_gap (j : ℕ) (x : ℤ) (w : Word) :
    hit j x w ↔ residue j (encode w) = (x : ZMod (3^j)) := by
  have hi : hit j x w ↔
      (numerator w : ZMod (3^j)) = ((2:ℤ)^w.length*x : ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [hit,Nat.cast_pow,Nat.cast_ofNat]
  have hu : IsUnit ((2:ZMod (3^j)) ^ w.length) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using unit_two j w.length
  have ht : (numerator w : ZMod (3^j)) =
      2^w.length * residue j (encode w) := by
    have h := residue_clear j (encode w)
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm] at h
    rw [numerator_gap,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
      ← h,← mul_assoc,← pow_add,Nat.sub_add_cancel (encode_ok w).2.1]
  rw [hi,ht,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hu.mul_right_inj]
theorem codes_step (k : ℕ) (f : List ℕ → ℝ) :
    ∑ g ∈ codes (k+1), f g =
      ∑ g ∈ codes k, (f g + f ((k+1-g.sum)::g)) := by
  let bump := fun g : List ℕ => (k+1-g.sum)::g
  have hd : Disjoint (codes k) ((codes k).image bump) := by
    apply disjoint_left.mpr
    intro v hv hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have ha := (mem_codes.mp hv).2
    have ht := (mem_codes.mp hu).2
    simp only [bump,List.sum_cons] at ha
    omega
  have hi : Set.InjOn bump ↑(codes k) := by
    intro u _ v _ he
    exact (List.cons.inj he).2
  rw [codes,sum_union hd,sum_image hi,sum_add_distrib]
theorem trial_gap (k : ℕ) (f : List ℕ → ℝ) :
    trial k (fun w => (3/ordQ:ℝ)^ones w * f (encode w)) =
      ordQ^k * ∑ g ∈ codes k, f g := by
  induction k generalizing f with
  | zero => simp [trial,ones,encode_nil,codes]
  | succ k ih =>
    let G := fun g : List ℕ => f g + f ((k+1-g.sum)::g)
    rw [trial_cat]
    refine (trial_eqOn k
      (g := fun w => ordQ * ((3/ordQ:ℝ)^ones w * G (encode w))) ?_).trans ?_
    · intro w hw
      simp only [trial,ones_append,ones,encode_zero,encode_one,hw,G,add_zero,pow_succ,ordP]
      field_simp [ordQ_pos.ne']
    · rw [trial_mul,ih,codes_step,pow_succ']
      exact (mul_assoc _ _ _).symm
end MathFind.Bridge.High
end
-- Ord.HighLift
noncomputable section
namespace MathFind.Bridge.High
open Ternary.Words Ternary.Shortcut Ternary.Syracuse Finset
open scoped Classical
def fibre (r j : ℕ) (x : ℤ) (w : Word) := mark (ones w=r) * probe j x w
theorem fibre_nonneg (r j : ℕ) (x : ℤ) (w : Word) : 0 ≤ fibre r j x w :=
  mul_nonneg (mark_nonneg _) (probe_nonneg _ _ _)
theorem count_eq_codes (k r : ℕ) (x : ZMod (3^r)) :
    MathFind.UpperTail.count k r x =
      ((codes k).filter fun g => g.length=r ∧ residue r g=x).card := by
  unfold MathFind.UpperTail.count
  refine card_bij (fun v _ => letters v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨h1,h2⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_codes.mpr ⟨valid_letters v,h1⟩,length_letters _,h2⟩
  · intro v _ u _ he
    exact letters_injective he
  · intro g hg
    obtain ⟨hm,hl,hr⟩ := mem_filter.mp hg
    obtain ⟨hv,hs⟩ := mem_codes.mp hm
    obtain ⟨v,rfl⟩ := letters_cover hv hs hl
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hs,hr⟩,rfl⟩
theorem full_fibre (k r : ℕ) (x : ℤ) :
    trial k (fibre r r x) =
      (MathFind.UpperTail.count k r (x : ZMod (3^r)) : ℝ) * ordQ^k * ordQ^r := by
  let f := fun g : List ℕ => if g.length=r ∧ residue r g=(x : ZMod (3^r)) then (1:ℝ) else 0
  have he (w : Word) : fibre r r x w = (3/ordQ)^ones w * f (encode w) * ordQ^r := by
    by_cases hr : ones w=r
    · by_cases hx : hit r x w
      · have hz := (hit_iff_gap r x w).mp hx
        simp [fibre,mark,probe,f,(encode_ok w).2.2,hr,hx,hz,div_pow,ordQ_pos.ne']
      · have hz := mt (hit_iff_gap r x w).mpr hx
        simp [fibre,mark,probe,f,(encode_ok w).2.2,hr,hx,hz,div_pow]
    · simp [fibre,mark,f,(encode_ok w).2.2,hr]
  rw [show fibre r r x = fun w => ordQ^r * ((3/ordQ)^ones w * f (encode w)) from funext fun w => (he w).trans (mul_comm ..),trial_mul,trial_gap,
    count_eq_codes,mul_comm ((Finset.card _):ℝ),mul_comm _ (ordQ^r)]
  congr 1
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
theorem lift_digit {j : ℕ} {x : ℤ} {w : Word} (hx : hit j x w) :
    hit (j+1) x w ∨ hit (j+1) (x+3^j) w ∨ hit (j+1) (x-3^j) w := by
  have hd : ¬(3:ℤ) ∣ 2^w.length := by
    simpa only [mul_one] using mt (cancel_two 1 w.length).mp (by decide)
  obtain ⟨y,hy⟩ := hx
  have ht : (3:ℤ) ∣ y ∨ (3:ℤ) ∣ y+2^w.length ∨ (3:ℤ) ∣ y-2^w.length := by
    have hq : 2^w.length % (3:ℤ) = 1 ∨ 2^w.length % (3:ℤ) = 2 := by omega
    have hm : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
    rcases hq with hq|hq <;> rcases hm with hm|hm|hm <;> omega
  rcases ht with h|h|h
  · left
    unfold hit
    rw [hy,pow_succ]
    exact mul_dvd_mul_left _ h
  · right; left
    unfold hit
    rw [show 2^w.length * (x+3^j) - numerator w =
      3^j * (y+2^w.length) by rw [mul_add,← sub_add_eq_add_sub,hy];ring,pow_succ]
    exact mul_dvd_mul_left _ h
  · right; right
    unfold hit
    rw [show 2^w.length * (x-3^j) - numerator w =
      3^j * (y-2^w.length) by rw [mul_sub,sub_right_comm,hy];ring,pow_succ]
    exact mul_dvd_mul_left _ h
theorem split_fibre {r j : ℕ} (hj : j < r) (x : ℤ) (w : Word) :
    3*fibre r j x w ≤ fibre r (j+1) x w + fibre r (j+1) (x+3^j) w +
      fibre r (j+1) (x-3^j) w := by
  have hl (y : ℤ) (hy : hit (j+1) y w) (hr : ones w=r) :
      fibre r (j+1) y w = (3:ℝ)^(j+1) := by simp [fibre,mark,probe,hr,hj,hy]
  have h0 := fibre_nonneg r (j+1) x w
  have h1 := fibre_nonneg r (j+1) (x+3^j) w
  have h2 := fibre_nonneg r (j+1) (x-3^j) w
  by_cases hr : ones w=r
  · by_cases hx : hit j x w
    · have hp : 3*fibre r j x w = (3:ℝ)^(j+1) := by
        simp [fibre,mark,probe,hr,hj.le,hx,pow_succ']
      rcases lift_digit hx with h|h|h
      · linarith only [hl _ h hr,hp,h1,h2]
      · linarith only [hl _ h hr,hp,h0,h2]
      · linarith only [hl _ h hr,hp,h0,h1]
    · have hz : fibre r j x w=0 := by simp [fibre,mark,probe,hx]
      linarith only [hz,h0,h1,h2]
  · have hz : fibre r j x w=0 := by simp [fibre,mark,hr]
    linarith only [hz,h0,h1,h2]
theorem lift_fibre (k r j : ℕ) (hj : j ≤ r) (x : ℤ) :
    ∃ y : ℤ, trial k (fibre r j x) ≤ trial k (fibre r r y) := by
  generalize he : r-j=n
  induction n generalizing j x with
  | zero =>
    have : j=r := by omega
    subst j
    exact ⟨x,le_rfl⟩
  | succ n ih =>
    have ht : j < r := by omega
    have hh := trial_mono k (split_fibre ht x)
    rw [trial_mul,trial_add,trial_add] at hh
    have hm : ∃ y : ℤ, trial k (fibre r j x) ≤ trial k (fibre r (j+1) y) := by
      by_contra! h
      linarith only [hh,h x,h (x+3^j),h (x-3^j)]
    obtain ⟨v,hv⟩ := hm
    obtain ⟨u,hu⟩ := ih (j+1) ht v (by omega)
    exact ⟨u,hv.trans hu⟩
theorem clipped_count (k r j : ℕ) (x : ℤ) :
    ∃ y : ZMod (3^r), trial k (fibre r (min j r) x) ≤
      (MathFind.UpperTail.count k r y : ℝ) * ordQ^k * ordQ^r := by
  obtain ⟨y,hy⟩ := lift_fibre k r _ (min_le_right j r) x
  exact ⟨y,hy.trans_eq (full_fibre k r y)⟩
end MathFind.Bridge.High
end
-- Ord.HighSections
noncomputable section
namespace MathFind.Bridge
open Finset Filter Real High
open scoped Classical
def highMark (k : ℕ) (w : Word) : ℝ := mark (13*k ≤ 50*ones w)
theorem sum_fibres (k j : ℕ) (x : ℤ) (good : ℕ → Prop) [DecidablePred good] :
    trial k (fun w => mark (good (ones w)) * probe (min j (ones w)) x w) =
      ∑ r ∈ (range (k+1)).filter good,
        trial k (fibre r (min j r) x) := by
  rw [← trial_sum k _ (fun r => fibre r (min j r) x)]
  apply trial_eqOn
  intro w hw
  have h : ones w ∈ range (k+1) := mem_range.mpr (by have := ones_le_length w; omega)
  simp only [fibre,mark]
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq]
  simp [h]
theorem trial_le_counts (k j : ℕ) (x : ℤ) (good : ℕ → Prop) [DecidablePred good] :
    ∃ y : (r : ℕ) → ZMod (3^r),
      trial k (fun w => mark (good (ones w)) * probe (min j (ones w)) x w) ≤
        ∑ r ∈ (range (k+1)).filter good, (MathFind.UpperTail.count k r (y r) : ℝ) * ordQ^k * ordQ^r := by
  rw [sum_fibres]
  choose y hy using fun r => clipped_count k r j x
  refine ⟨y, sum_le_sum fun r hr => ?_⟩
  exact hy r
theorem high_word_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (j : ℕ) (x : ℤ),
      trial k (fun w => highMark k w * probe (min j (ones w)) x w) ≤ exp (-c₀*k) := by
  filter_upwards [MathFind.UpperTail.upper_tail] with k h
  intro j x
  obtain ⟨y,hy⟩ := trial_le_counts k j x (fun r => 13*k ≤ 50*r)
  have h' : -(k:ℝ)/40000 = -c₀*k := by unfold c₀; ring
  refine hy.trans (le_trans ?_ ((h y).trans_eq (by rw [h'])))
  apply sum_le_sum
  intro r hr
  have ht : 13*k ≤ 50*r := (mem_filter.mp hr).2
  rw [mul_assoc,← pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_pow_le_pow_left₀ (n:=50) (by positivity) (by norm_num)
  rw [← pow_mul,← pow_mul,mul_comm k 50,pow_mul (3/4:ℝ)]
  refine (pow_le_pow_of_le_one ordQ_pos.le ordQ_le
    (by omega : 63*k ≤ (k+r)*50)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg ordQ_pos.le _) ((pow_le_pow_left₀ ordQ_pos.le ordQ_range.2.le _).trans (by norm_num)) _
theorem high_mark_window {d a b : ℕ} (hab : a < b) (ha : d ∣ a) (hb : d ∣ b)
    (u v t : Word) (hu : u.length=a) (hv : v.length=b-a) :
    mark (bad d ((u++v)++t) a b) = highMark (b-a) v := by
  have h := count_window u v t hu (show (u++v).length=b by rw [List.length_append]; omega)
  unfold bad Ternary.Cover.high highMark
  simp only [h,ha,hb,true_and]
theorem high_sections_threshold :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ d : ℕ, HighSections d J := by
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp high_word_eventually
  refine ⟨J₀,?_⟩
  intro J hh d a b hab ha hb hlen u hu
  refine ⟨highMark (b-a), fun _ => mark_nonneg _, ?_, hJ _ (hh.trans hlen)⟩
  intro v hv t
  exact (high_mark_window hab ha hb u v t hu hv).le
end MathFind.Bridge
end
-- Ord.RawVisible
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge Finset Real
open scoped Classical
variable {d k : ℕ} {ε σ : ℝ}
def allowance : ℝ := 1/640000
theorem allowance_small : 4*allowance ≤ c₀/4 := by norm_num [allowance,c₀]
end MathFind.Raw
end
-- Ord.Marked.Estimates
noncomputable section
namespace Collatz.Marked
open MathFind.Bridge MathFind.Raw Finset Real Ternary.Cover
open scoped Classical
def BinEstimate (d H : ℕ) (ε σ F C B r : ℝ) : Prop :=
  ∀ j h : ℕ, ∀ x : ℤ, ∀ z : Word → ℝ,
    (∀ w : Word, w.length = (h+1)*d → |z w| ≤ 1) →
    (∀ u v : Word, u.length = (h+1)*d → v.length = (h+1)*d →
      visible d ((h+1)*d) u v → z u = z v) →
    ∃ bins : Finset ℕ, (∀ m ∈ bins, (sizeLog d (j-1) h)^2 ≤ C*m) ∧
      |trial ((h+1)*d) (fun w => z w * flag d j h x w)| ≤
        B * MathFind.Bridge.decay d r (j,h) + ∑ m ∈ bins, exp (F*m) * trial ((h+1)*d)
          (fun w => |z w| * mark (σ*m ≤ cover d H ((h+1)*d) ε w))
theorem visible_bound {d H₀ : ℕ} {ε σ F C r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hb : ∀ H ≥ H₀, ∃ B : ℝ, 0 ≤ B ∧ BinEstimate d H ε σ F C B r) :
    VisibleBound d H₀ ε σ F C := by
  intro H hH
  obtain ⟨B,hB,h⟩ := hb H hH
  exact ⟨fun p => B * MathFind.Bridge.decay d r p, (decay_summable hd hr).mul_left B,
    fun _ => mul_nonneg hB (exp_pos _).le, h⟩
private theorem shift_cost (d j h : ℕ) :
    (sizeLog d j h)^2 ≤ 4 * (sizeLog d (j-1) h)^2 := by
  let a := 2 + ((j+2:ℕ):ℝ) + (((h+1)*d:ℕ):ℝ)
  let b := 2 + ((j-1+2:ℕ):ℝ) + (((h+1)*d:ℕ):ℝ)
  have ha : 1 ≤ a := by
    unfold a
    linarith [Nat.cast_nonneg (α:=ℝ) (j+2), Nat.cast_nonneg (α:=ℝ) ((h+1)*d)]
  have hb : 2 ≤ b := by
    unfold b
    linarith [Nat.cast_nonneg (α:=ℝ) (j-1+2), Nat.cast_nonneg (α:=ℝ) ((h+1)*d)]
  have hab : a ≤ b+1 := by
    have hj : ((j+2:ℕ):ℝ) ≤ ((j-1+2:ℕ):ℝ) + 1 := by
      exact_mod_cast (show j+2 ≤ j-1+2+1 by omega)
    unfold a b
    linarith
  have ht := log_le_log (by linarith : 0 < a) (show a ≤ b^2 by nlinarith)
  rw [Real.log_pow] at ht
  norm_num at ht
  change (log a)^2 ≤ 4*(log b)^2
  nlinarith [log_nonneg ha]
theorem outside {d j h L : ℕ} {H : ℕ → ℕ} {ε δ σ F C B r : ℝ}
    (he : 4*ε ≤ c₀/4) (hd : 0 < δ) (hl : 0 < L)
    (hL : F+1 < c₀/2*σ*(1+δ)^L) (hs : 0 < σ) (hC : 0 < C)
    (hb : BinEstimate d (H L) ε σ F C B r) (x : ℤ)
    (z : Word → ℝ) (hz : ∀ w, |z w| ≤ 1)
    (hv : ∀ a b, visible d ((h+1)*d) a b → z a = z b) :
    let E := closeEvent d ((h+1)*d) H L ε δ (cutoff d j h σ (4*C))
    |trial ((h+1)*d) (fun w => z w * mark (¬E w) * flag d j h x w)| ≤
      B * MathFind.Bridge.decay d r (j,h) +
        geoCost * MathFind.Bridge.decay d (1/(2*(4*C))) (j,h) := by
  let N := (h+1)*d
  let u := cutoff d j h σ (4*C)
  let E := closeEvent d N H L ε δ u
  let f := fun w => z w * mark (¬E w)
  have hf (w : Word) (_ : w.length = N) : |f w| ≤ 1 := by
    by_cases hw : E w <;> simp [f,mark,hw,hz w]
  have hm (a b : Word) (_ : a.length = N) (_ : b.length = N)
      (ha : visible d N a b) : f a = f b := by
    unfold f E
    rw [hv a b ha, closeEvent_visible ha H L ε δ u]
  obtain ⟨bins,ht,hb'⟩ := hb j h x f hf hm
  have hc : 0 < 4*C := by positivity
  have ht' (m) (hm : m ∈ bins) : (sizeLog d j h)^2 ≤ 4*C*m := by
    rw [mul_assoc]
    exact (shift_cost d j h).trans (mul_le_mul_of_nonneg_left (ht m hm) (by norm_num))
  refine hb'.trans (add_le_add_right (le_trans ?_ (bins_decay bins hc ht')) _)
  apply sum_le_sum
  intro m hm
  have hu : u ≤ σ*m := by
    unfold u cutoff
    rw [div_le_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left (ht' m hm) hs.le]
  refine le_trans ?_ (fee_bound c₀_pos he hd hl hL
    (probability_verified d (H 0) N ε) m hu)
  unfold MathFind.Bridge.fee
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply trial_mono
  intro w
  change |f w| * mark (σ*m ≤ cover d (H L) N ε w) ≤
    mark (¬E w ∧ σ*m ≤ cover d (H L) N ε w)
  by_cases hw : E w <;> by_cases hw' : σ*m ≤ cover d (H L) N ε w <;>
    simp [f,mark,hw,hw',hz w]
theorem inside {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ A : ℝ}
    (ha : A*δ ≤ c₀/8) (he : 4*ε ≤ c₀/4) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c₀/8)
    (hg : GapInput d j h x H L K ε δ c₀ A) (u : ℝ)
    (z : Word → ℝ) (hz : ∀ w, |z w| ≤ 1) :
    |trial ((h+1)*d) (fun w =>
        z w * mark (closeEvent d ((h+1)*d) H L ε δ u w) * flag d j h x w)| ≤
      (∑ i ∈ range L, 4*K i) * exp (-(c₀/2) * u) := by
  refine (trial_abs _ _).trans ?_
  have hn (w : Word) (i : ℕ) : 0 ≤ portion d j h x H ε δ u i w :=
    mul_nonneg (mark_nonneg _) (abs_nonneg _)
  have hm (w : Word) :
      |z w * mark (closeEvent d ((h+1)*d) H L ε δ u w) * flag d j h x w| ≤
        ∑ i ∈ range L, portion d j h x H ε δ u i w := by
    by_cases ht : closeEvent d ((h+1)*d) H L ε δ u w
    · obtain ⟨i,hi,xs,hx,_,hu,hgaps⟩ := event_witness (ok := bad d w) (ε := ε)
        (a := 0) (b := (h+1)*d) (δ := δ) (u := u) (L := L)
        hh.monotone (Nat.zero_le _) ht
      have hw : ∃ ys, fixedGap d ((h+1)*d) H ε δ i ys w ∧ u ≤ covered ys :=
        ⟨xs,⟨hx,hgaps⟩,hu⟩
      refine le_trans ?_ (single_le_sum (fun i _ => hn w i) (mem_range.mpr hi))
      simpa [portion,mark,ht,hw,abs_mul] using
        mul_le_mul_of_nonneg_right (hz w) (abs_nonneg (flag d j h x w))
    · simp [mark,ht]
      exact sum_nonneg fun i _ => hn w i
  refine (trial_mono _ hm).trans ?_
  rw [trial_sum _ _ (portion d j h x H ε δ u),sum_mul]
  exact sum_le_sum fun i hi => portion_pay c₀_pos ha he hk hh hr hg u i (mem_range.mp hi)
end Collatz.Marked
end
-- Ord.Marked.Uniform
noncomputable section
namespace Collatz.Marked
open MathFind.Bridge MathFind.Raw Finset Real Ternary.Cover
open scoped Classical
private theorem combine {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (B D E : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ d p,
      B * decay d r p + D * decay d s p + E * decay d t p ≤ K * decay d c p := by
  let c := min r (min s t)
  refine ⟨|B| + |D| + |E| + 1, c, by positivity, by unfold c; positivity, ?_⟩
  intro d p
  have term (a u : ℝ) (hu : c ≤ u) : a * decay d u p ≤ |a| * decay d c p := by
    refine mul_le_mul (le_abs_self a) ?_ (exp_pos _).le (abs_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (sq_nonneg _))
  refine le_trans (add_le_add (add_le_add (term B r (min_le_left _ _))
    (term D s ((min_le_right _ _).trans (min_le_left _ _))))
    (term E t ((min_le_right _ _).trans (min_le_right _ _)))) ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le
theorem input_bins [hb : Fact OMA.R_oeis_a391769_R2.H1] {d : ℕ} (de : d = 2^60) :
    ∃ H₀ : ℕ, ∃ σ r : ℝ, 0 < σ ∧ 0 < r ∧ ∀ H ≥ H₀, ∃ B : ℝ, 0 ≤ B ∧
      BinEstimate d H allowance σ (multiplier d) (coefficient d) B r := by
  exact hb.out ones numerator trial rfl rfl
    (by intro i w; cases i <;> rfl) (by intro i w; cases i <;> rfl)
    (fun _ => rfl) (fun _ _ => rfl)
    Ternary.Cover.covered (price logSegment logGap) Legal
    rfl (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) d de
theorem signed [Fact OMA.R_oeis_a391769_R2.H1] {d k : ℕ} (hd : Settings d k) (de : d = 2^60) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ j h : ℕ, ∀ x : ℤ, ∀ z : Word → ℝ,
      (∀ w, |z w| ≤ 1) →
      (∀ a b, visible d ((h+1)*d) a b → z a = z b) →
      |trial ((h+1)*d) (fun w => z w * flag d j h x w)| ≤ K * decay d c (j,h) := by
  obtain ⟨H₀,σ,r,hs,hr,hbins⟩ := input_bins de
  let F := multiplier d
  let C := coefficient d
  have hC : 0 < C := coefficient_pos d
  let A := (|F|+1)/σ
  have ha : 0 < A := by unfold A; positivity
  have hF : F+1 ≤ A*σ := by
    unfold A
    rw [div_mul_cancel₀ _ hs.ne']
    exact add_le_add_left (le_abs_self F) _
  obtain ⟨K,hK,hgap⟩ := gaps_of_visible hd.pos hC ha hF (visible_bound hd.pos hr hbins)
  obtain ⟨J,hhigh⟩ := high_sections_threshold
  let δ := c₀/8/A
  have hc := c₀_pos
  have hδ : 0 < δ := by unfold δ; positivity
  have haδ : A*δ ≤ c₀/8 := by
    unfold δ
    rw [mul_div_cancel₀ _ ha.ne']
  obtain ⟨L,hl,hL⟩ := choose_length hδ hs hc F
  obtain ⟨H,h0,hh,hprice⟩ := thresholds hc K (max H₀ J)
  have scales (i : ℕ) : max H₀ J ≤ H i := h0 ▸ hh.monotone (Nat.zero_le i)
  obtain ⟨B,_,hb⟩ := hbins (H L) ((le_max_left _ _).trans (scales L))
  let D := 4*C
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨M,c,hM,hc',hcombine⟩ := combine hr (by positivity : 0 < 1/(2*D))
    (by positivity : 0 < c₀*σ/(2*D)) B geoCost (∑ i ∈ range L, 4*K (H i))
  refine ⟨M,c,hM,hc',?_⟩
  intro j h x z hz hv
  have hg : GapInput d j h x H L (fun i => K (H i)) allowance δ c₀ A := by
    apply fixed_to_gap ha.le
    intro i _ xs hw
    exact separated_of_sections (hK (H i))
      (hgap _ ((le_max_left _ _).trans (scales i)))
      (hhigh _ ((le_max_right _ _).trans (scales (i+1))) d) hw
  let u := cutoff d j h σ D
  let E := closeEvent d ((h+1)*d) H L allowance δ u
  have split (w : Word) : z w * flag d j h x w =
      z w * mark (¬E w) * flag d j h x w + z w * mark (E w) * flag d j h x w := by
    by_cases hw : E w <;> simp [mark,hw]
  simp_rw [split]
  rw [trial_add]
  have hi := inside haδ allowance_small (fun i => hK (H i)) hh hprice hg u z hz
  have hu : -(c₀/2)*u = -(c₀*σ/(2*D))*(sizeLog d j h)^2 := by
    unfold u cutoff
    ring
  rw [hu] at hi
  refine (abs_add_le _ _).trans ((add_le_add ?_ hi).trans (hcombine d (j,h)))
  exact outside (j:=j) (h:=h) (H:=H) allowance_small hδ hl hL hs hC hb x z hz hv
theorem block_settings : Settings (2^60) 48 :=
  settings_scaled 48 60 (by norm_num) (by norm_num) (by norm_num)
    entropy_large (by norm_num [reserve])
end Collatz.Marked
end
-- Ord.Profile.Rate
noncomputable section
namespace Collatz.Profile
open Real Filter MathFind.Bridge
open scoped Topology
def rate (c : ℝ) (k : ℕ) : ℝ := exp (-c * (log (2 + (k:ℝ)))^2)
theorem rate_pos (c : ℝ) (k : ℕ) : 0 < rate c k := exp_pos _
theorem rate_mono {c : ℝ} (hc : 0 < c) {k l : ℕ} (h : k ≤ l) :
    rate c l ≤ rate c k := by
  have h₁ := log_le_log (by positivity : 0 < 2+(k:ℝ))
    (show 2 + (k:ℝ) ≤ 2 + l by gcongr)
  have h₂ : 0 ≤ log (2 + (k:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith) (by linarith))
theorem rate_weight {c : ℝ} (hc : 0 < c) (m k : ℕ) :
    (2 + (k:ℝ))^m * rate c k ≤ exp ((m:ℝ)^2 / (2*c)) * rate (c/2) k := by
  have he := exp_nat_mul (log (2+(k:ℝ))) m
  rw [exp_log (by positivity)] at he
  unfold rate
  rw [← he, ← exp_add, ← exp_add, exp_le_exp]
  have h : (m:ℝ)*log (2+k) - c/2 * (log (2+k))^2 ≤ (m:ℝ)^2 / (2*c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg ((m:ℝ) - c * log (2+k))]
  linarith only [h]
theorem rate_shift {c : ℝ} (hc : 0 < c) (d k r : ℕ) (hr : r ≤ d) :
    rate c k ≤ exp (c * log (2+(d:ℝ))^2) * rate (c/2) (r+k) := by
  have hh : 2 + ((r+k:ℕ):ℝ) ≤ (2 + (d:ℝ)) * (2 + k) := by
    push_cast
    nlinarith [Nat.cast_le (α:=ℝ) |>.mpr hr, Nat.cast_nonneg (α:=ℝ) k,
      Nat.cast_nonneg (α:=ℝ) d]
  have hl := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at hl
  have hn := log_nonneg (show 1 ≤ 2 + ((r+k:ℕ):ℝ) by
    linarith [Nat.cast_nonneg (α:=ℝ) (r+k)])
  have h : log (2+((r+k:ℕ):ℝ))^2 ≤ 2*(log (2+(d:ℝ))^2 + log (2+(k:ℝ))^2) := by
    nlinarith [sq_nonneg (log (2+(d:ℝ))-log (2+(k:ℝ)))]
  unfold rate
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]
theorem rate_sum {c : ℝ} (hc : 0 < c) : Summable (rate c) := by
  refine Summable.of_nonneg_of_le (fun k => (rate_pos c k).le) ?_
    (token_summable.mul_left (exp (4/c)))
  intro k
  have hl := log_le_log (by positivity : 0 < 1+(k:ℝ))
    (show 1+(k:ℝ) ≤ 2+k by linarith)
  have hs : 4*log (2+(k:ℝ)) - c*(log (2+k))^2 ≤ 4/c := by
    rw [le_div_iff₀ hc]
    nlinarith only [sq_nonneg (c * log (2+(k:ℝ)) - 2)]
  unfold rate token Ternary.Cover.logGap
  rw [← exp_add, exp_le_exp]
  linarith only [hl, hs]
theorem rate_zero {c : ℝ} (hc : 0 < c) : Tendsto (rate c) atTop (𝓝 0) :=
  (rate_sum hc).tendsto_atTop_zero
theorem rate_split {c : ℝ} (hc : 0 < c) (k i : ℕ) :
    rate c (k+i) ≤ rate (c/2) k * rate (c/2) i := by
  have he : rate c (k+i) = rate (c/2) (k+i) * rate (c/2) (k+i) := by
    unfold rate
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact mul_le_mul (rate_mono (by positivity) (by omega))
    (rate_mono (by positivity) (by omega)) (rate_pos _ _).le (rate_pos _ _).le
theorem limit_of_steps {α : Type*} (F : ℕ → α → ℝ) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (step : ∀ k x, |F (k+1) x - F k x| ≤ C * rate c k) :
    ∃ f : α → ℝ, ∃ B : ℝ, 0 < B ∧ (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x))) ∧
      ∀ k x, |F k x - f x| ≤ B * rate (c/2) k := by
  let d := fun k => C * rate c k
  have hd : Summable d := (rate_sum hc).mul_left _
  have bound (x : α) (k : ℕ) : dist (F k x) (F k.succ x) ≤ d k := by
    rw [dist_comm, Real.dist_eq]
    exact step k x
  have conv (x : α) : ∃ a, Tendsto (fun k => F k x) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (Summable.of_nonneg_of_le (fun _ => dist_nonneg) (bound x) hd))
  choose f hf using conv
  have hh := rate_sum (show 0 < c/2 by positivity)
  have hp := hh.tsum_pos (fun i => (rate_pos _ i).le) 0 (rate_pos _ _)
  refine ⟨f, C * ∑' i, rate (c/2) i, by positivity, hf, ?_⟩
  intro k x
  rw [← Real.dist_eq]
  refine (dist_le_tsum_of_dist_le_of_tendsto d (bound x) hd (hf x) k).trans ?_
  have hs : Summable (fun i => d (k+i)) := by
    simpa only [add_comm k] using (summable_nat_add_iff k).mpr hd
  calc
    _ ≤ ∑' i, C * (rate (c/2) k * rate (c/2) i) :=
      hs.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (rate_split hc k i) hC.le)
        ((hh.mul_left _).mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_mul_left]; ring
end Collatz.Profile
end
-- Ord.Profile.Block
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge MathFind.Raw Finset Real
structure Reads (d n : ℕ) (Z : Word → ℝ) : Prop where
  bound : ∀ w : Word, w.length = n → |Z w| ≤ 1
  same : ∀ u v : Word, u.length = n → v.length = n → visible d n u v → Z u = Z v
def raw (x : ℤ) (w : Word) : ℝ :=
  if hit (ones w) x w then (3:ℝ)^(ones w) else 0
private def stopped (x : ℤ) (w : Word) (j : ℕ) : ℝ :=
  let n := min j (ones w)
  if hit n x w then (3:ℝ)^n else 0
private theorem difference (j : ℕ) (x : ℤ) (w : Word) :
    score j x w = stopped x w (j+1) - stopped x w j := by
  by_cases h : j < ones w
  · simp only [score, h, ↓reduceIte, stopped, min_eq_left (show j+1 ≤ ones w from h), min_eq_left h.le]
  · simp only [score, h, ↓reduceIte, stopped,
      min_eq_right (not_lt.mp h), min_eq_right (by omega : ones w ≤ j+1), sub_self]
theorem sum_scores (x : ℤ) (w : Word) {n : ℕ} (hn : w.length ≤ n) :
    ∑ j ∈ range n, score j x w = raw x w - 1 := by
  simp_rw [difference]
  rw [sum_range_sub]
  simp [stopped, min_eq_right ((High.ones_le_length w).trans hn), raw]
private theorem new_score (x : ℤ) (w : Word) (j d h : ℕ) :
    flag d j h x w = score j x w - score j x (w.take (h*d)) := by
  unfold flag
  split
  next hh => simp [score,not_lt.mpr hh]
  next hh =>
    have he := score_append j x (w.take (h*d)) (w.drop (h*d)) (by omega)
    rw [List.take_append_drop] at he
    rw [he, sub_self]
theorem block_difference (x : ℤ) (w : Word) (d h : ℕ) :
    ∑ j ∈ range w.length, flag d j h x w = raw x w - raw x (w.take (h*d)) := by
  simp_rw [new_score]
  rw [sum_sub_distrib, sum_scores _ _ le_rfl,
    sum_scores _ _ (by simp), sub_sub_sub_cancel_right]
def full (k : ℕ) (x : ℤ) (G : Word → ℝ) : ℝ :=
  trial k (fun w => G w * raw x w)
def BlockBound (d : ℕ) (B c : ℝ) : Prop :=
  ∀ h : ℕ, ∀ x : ℤ, ∀ G : Word → ℝ, Reads d (h*d+d) G →
    |full (h*d+d) x G - full (h*d) x (fun u => trial d (fun v => G (u++v)))| ≤
      B * rate c (h*d)
private theorem fresh (k d : ℕ) (x : ℤ) (G : Word → ℝ) :
    full k x (fun u => trial d (fun v => G (u++v))) =
      trial (k+d) (fun w => G w * raw x (w.take k)) := by
  unfold full
  rw [trial_cat]
  apply trial_eqOn
  intro u hu
  simp only [← hu, List.take_left]
  rw [mul_comm, ← trial_mul]
  exact trial_eqOn _ fun v _ => mul_comm _ _
theorem block_expansion (d h : ℕ) (x : ℤ) (G : Word → ℝ) :
    full (h*d+d) x G - full (h*d) x (fun u => trial d (fun v => G (u++v))) =
    ∑ j ∈ range (h*d+d), trial (h*d+d) (fun w => G w * flag d j h x w) := by
  rw [fresh, full, ← trial_sub, ← trial_sum _ _ (fun j w => G w * flag d j h x w)]
  apply trial_eqOn
  intro w hw
  rw [← mul_sub, ← mul_sum, ← hw, block_difference]
private theorem extend_test {d n : ℕ} {G : Word → ℝ} (hg : Reads d n G) :
    ∃ Z : Word → ℝ, (∀ w, |Z w| ≤ 1) ∧
      (∀ a b, visible d n a b → Z a = Z b) ∧ (∀ w : Word, w.length = n → Z w = G w) := by
  let pad := fun w : Word => (w.take n) ++ List.replicate (n - w.length) false
  have hp (w : Word) : (pad w).length = n := by
    simp only [pad, List.length_append, List.length_take, List.length_replicate]
    omega
  have hz (i : ℕ) : ones (List.replicate i false) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ, ones, ih]
  have hv (w : Word) : visible d n (pad w) w := by
    intro i hi _
    unfold pad
    rw [List.take_append, ones_append, List.take_replicate, hz, add_zero, List.take_take,
      min_eq_left hi]
  refine ⟨fun w => G (pad w), fun w => hg.bound _ (hp w), ?_, ?_⟩
  · intro a b hab
    apply hg.same _ _ (hp a) (hp b)
    intro i hi hdi
    rw [hv a i hi hdi, hv b i hi hdi, hab i hi hdi]
  · intro w hw
    exact hg.same _ _ (hp w) hw (hv w)
private theorem drop_trit {c : ℝ} (hc : 0 < c) (d j h : ℕ) :
    decay d c (j,h) ≤ rate c (h*d+d) := by
  have hl : log (2 + ((h*d+d:ℕ):ℝ)) ≤ sizeLog d j h := by
    unfold sizeLog
    rw [add_mul, one_mul]
    exact log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (j+2)])
  have hn := log_nonneg (show 1 ≤ 2+((h*d+d:ℕ):ℝ) by
    linarith [Nat.cast_nonneg (α:=ℝ) (h*d+d)])
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by dsimp; nlinarith) (by linarith))
theorem blocks [Fact OMA.R_oeis_a391769_R2.H1] {d a : ℕ} (hd : Settings d a) (de : d = 2^60) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ BlockBound d B c := by
  obtain ⟨K,c,hK,hc,h⟩ := Marked.signed hd de
  refine ⟨K * exp ((1:ℝ)^2/(2*c)), c/2, by positivity, by positivity, ?_⟩
  intro l x G hg
  obtain ⟨Z,hz,hv,he⟩ := extend_test hg
  have term (j : ℕ) :
      |trial (l*d+d) (fun w => G w * flag d j l x w)| ≤ K * rate c (l*d+d) := by
    have e := h j l x Z hz (by rw [Nat.succ_mul]; exact hv)
    rw [Nat.succ_mul] at e
    have hz' : trial (l*d+d) (fun w => G w * flag d j l x w) =
        trial (l*d+d) (fun w => Z w * flag d j l x w) :=
      trial_eqOn _ fun w hw => by rw [he w hw]
    rw [hz']
    exact e.trans (mul_le_mul_of_nonneg_left (drop_trit hc _ _ _) hK.le)
  rw [block_expansion]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => term j)).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_left_comm, mul_assoc]
  have hw := rate_weight hc 1 (l*d+d)
  rw [Nat.cast_one, pow_one] at hw
  apply mul_le_mul_of_nonneg_left _ hK.le
  exact (mul_le_mul_of_nonneg_right (by linarith : ((l*d+d:ℕ):ℝ) ≤ 2+↑(l*d+d))
    (rate_pos _ _).le).trans (hw.trans
      (mul_le_mul_of_nonneg_left (rate_mono (by positivity) (by omega)) (exp_pos _).le))
end Collatz.Profile
end
-- Ord.Profile.Tree
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge ApplegateLagarias
def q : ℝ := ordQ
def paths : ℕ → ℤ → (Word → ℤ → ℝ) → ℝ
  | 0, x, F => F [] x
  | n+1, x, F =>
    q * paths n (2*x) (fun w y => F (false::w) y) +
    if 3 ∣ 2*x-1 then q^2 * paths n ((2*x-1)/3) (fun w y => F (true::w) y) else 0
def live (y : ℤ) : ℝ := if 3 ∣ y then 0 else 1
theorem paths_congr (n : ℕ) (x : ℤ) {F G : Word → ℤ → ℝ}
    (h : ∀ w : Word, w.length = n → ∀ y, F w y = G w y) :
    paths n x F = paths n x G := by
  induction n generalizing x F G with
  | zero => exact h [] rfl x
  | succ n ih =>
    rw [paths, paths, ih (2*x) (F:=fun w y => F (false::w) y)
        (G:=fun w y => G (false::w) y) (fun w hw => h _ (by simp [hw])),
      ih ((2*x-1)/3) (F:=fun w y => F (true::w) y)
        (G:=fun w y => G (true::w) y) (fun w hw => h _ (by simp [hw]))]
theorem paths_add (n : ℕ) (x : ℤ) (F G : Word → ℤ → ℝ) :
    paths n x (fun w y => F w y + G w y) = paths n x F + paths n x G := by
  induction n generalizing x F G with
  | zero => rfl
  | succ n ih =>
    rw [paths, paths, paths, ih, ih]
    split <;> ring
theorem paths_mul (n : ℕ) (x : ℤ) (a : ℝ) (F : Word → ℤ → ℝ) :
    paths n x (fun w y => a * F w y) = a * paths n x F := by
  induction n generalizing x F with
  | zero => rfl
  | succ n ih =>
    rw [paths, paths, ih, ih]
    split <;> ring
theorem paths_sub (n : ℕ) (x : ℤ) (F G : Word → ℤ → ℝ) :
    paths n x (fun w y => F w y - G w y) = paths n x F - paths n x G := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (G _ _)]
  rw [paths_add, paths_mul, neg_one_mul]
@[simp] theorem paths_zero (n : ℕ) (x : ℤ) : paths n x (fun _ _ => 0) = 0 := by
  simpa using paths_mul n x 0 (fun _ _ => 1)
theorem paths_cut (k n : ℕ) (x : ℤ) (F : Word → ℤ → ℝ) :
    paths (k+n) x F =
      paths k x (fun u y => paths n y (fun v z => F (u++v) z)) := by
  induction k generalizing x F with
  | zero => simp [paths]
  | succ k ih => rw [Nat.succ_add, paths, ih, ih, paths]; rfl
theorem full_paths (n : ℕ) (x : ℤ) (Z : Word → ℝ) :
    full n x Z = paths n x (fun w _ => Z w) := by
  induction n generalizing x Z with
  | zero => simp [full,trial,raw,ones,paths]
  | succ n ih =>
    have h₀ (w : Word) : raw x (false::w) = raw (2*x) w := by
      simp only [raw,ones,hit_false]
    rw [paths, ← ih (2*x) (fun w => Z (false::w)),
      ← ih ((2*x-1)/3) (fun w => Z (true::w))]
    unfold full
    rw [trial]
    simp_rw [h₀]
    by_cases h : 3 ∣ 2*x-1
    · have h₁ (w : Word) : Z (true::w) * raw x (true::w) =
          3 * (Z (true::w) * raw ((2*x-1)/3) w) := by
        simp only [raw,ones,hit_true,h,true_and,pow_succ]
        split <;> ring
      simp_rw [h₁]
      rw [trial_mul, if_pos h, q, ordP]
      ring
    · have h₁ (w : Word) : Z (true::w) * raw x (true::w) = 0 := by
        simp [raw,ones,hit_true,h]
      simp_rw [h₁]
      rw [trial_const, if_neg h, q]
      ring
end Collatz.Profile
end
-- Ord.Profile.Probe
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge
def observe (k : ℕ) (x : ℤ) (Z : Word → ℝ) (F : ℤ → ℝ) : ℝ :=
  paths k x (fun w y => Z w * F y)
def Small (d : ℕ) (c : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ h : ℕ, ∀ x : ℤ, ∀ Z : Word → ℝ, Reads d (h*d) Z →
    |observe (h*d) x Z F| ≤ A * rate c (h*d)
theorem Small.scale {d : ℕ} {c : ℝ} {F : ℤ → ℝ} (hf : Small d c F) (a : ℝ) (ha : 0 < a) :
    Small d c (fun y => a * F y) := by
  obtain ⟨A,hA,hf⟩ := hf
  refine ⟨a*A, by positivity, ?_⟩
  intro h x Z hz
  unfold observe
  simp_rw [mul_left_comm (Z _) a]
  rw [paths_mul, abs_mul, abs_of_pos ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf h x Z hz) ha.le
def probe (k : ℕ) (Z : Word → ℝ) (g : ℕ → ℝ) (w : Word) : ℝ :=
  Z (w.take k) * g (ones w - ones (w.take k))
theorem probe_append {k : ℕ} (Z : Word → ℝ) (g : ℕ → ℝ)
    {u : Word} (hu : u.length = k) (v : Word) :
    probe k Z g (u++v) = Z u * g (ones v) := by
  simp [probe, ← hu, ones_append]
theorem Reads.probe {d k l : ℕ} {Z : Word → ℝ} {g : ℕ → ℝ}
    (hz : Reads d k Z) (hk : d ∣ k) (hl : d ∣ l) (hg : ∀ i, |g i| ≤ 1) :
    Reads d (k+l) (Profile.probe k Z g) := by
  have ht (w : Word) (hw : w.length = k+l) : (w.take k).length = k := by
    rw [List.length_take, hw, min_eq_left (by omega)]
  constructor
  · intro w hw
    rw [Profile.probe, abs_mul]
    exact (mul_le_mul (hz.bound _ (ht w hw)) (hg _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · intro u v hu hv he
    have e : visible d k (u.take k) (v.take k) := by
      intro i hi hdi
      simp only [List.take_take,min_eq_left hi]
      exact he _ (by omega) hdi
    unfold Profile.probe
    rw [hz.same _ _ (ht u hu) (ht v hv) e, visible_ones he hu hv (dvd_add hk hl),
      he k (by omega) hk]
def excess (d : ℕ) (g : ℕ → ℝ) (y : ℤ) : ℝ :=
  paths d y (fun w _ => g (ones w)) - trial d (fun w => g (ones w))
theorem probe_identity (k d : ℕ) (x : ℤ) (Z : Word → ℝ) (g : ℕ → ℝ) :
    full (k+d) x (probe k Z g) -
      full k x (fun u => trial d (fun v => probe k Z g (u++v))) =
    observe k x Z (excess d g) := by
  rw [full_paths, full_paths, paths_cut, ← paths_sub]
  apply paths_congr
  intro u hu y
  simp_rw [probe_append Z g hu]
  rw [paths_mul, trial_mul, excess, mul_sub]
theorem excess_bound {d : ℕ} {B c : ℝ} (hb : BlockBound d B c)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (h : ℕ) (x : ℤ)
    (Z : Word → ℝ) (hz : Reads d (h*d) Z) :
    |observe (h*d) x Z (excess d g)| ≤ B * rate c (h*d) := by
  rw [← probe_identity]
  exact hb h x _ (hz.probe (dvd_mul_left _ _) (dvd_refl _) hg)
def noneHit (m : ℕ) : ℝ := if m = 0 then 1 else 0
theorem doublings (n : ℕ) (x : ℤ) (F : ℤ → ℝ) :
    paths n x (fun w y => noneHit (ones w) * F y) = q^n * F (2^n*x) := by
  induction n generalizing x with
  | zero => simp [paths,noneHit,ones]
  | succ n ih =>
    rw [paths]
    simp only [ones, noneHit, Nat.succ_ne_zero, ↓reduceIte, zero_mul,
      paths_zero, mul_zero, ite_self, add_zero]
    change q * paths n (2*x) (fun w y => noneHit (ones w) * F y) = _
    rw [ih, pow_succ' q, pow_succ (2:ℤ), mul_assoc, mul_assoc]
theorem rotate (k n : ℕ) (x : ℤ) (Z : Word → ℝ) (F : ℤ → ℝ) :
    observe (k+n) x (probe k Z noneHit) F =
      q^n * observe k x Z (fun y => F (2^n*y)) := by
  unfold observe
  rw [paths_cut, ← paths_mul k]
  apply paths_congr
  intro u hu y
  simp_rw [probe_append Z noneHit hu, mul_assoc (Z u)]
  rw [paths_mul, doublings, mul_left_comm]
theorem rotated_excess {d : ℕ} {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hb : BlockBound d B c) {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (r : ℕ) :
    Small d c (fun y => excess d g (2^(r*d)*y)) := by
  have hq : 0 < q := ordQ_pos
  refine ⟨B / q^(r*d), by positivity, ?_⟩
  intro h x Z hz
  have hz' : Reads d ((h+r)*d) (probe (h*d) Z noneHit) := by
    rw [add_mul]
    exact hz.probe (dvd_mul_left _ _) (dvd_mul_left _ _)
      (by intro i; unfold noneHit; split <;> norm_num)
  have he := excess_bound hb hg (h+r) x _ hz'
  rw [add_mul, rotate, abs_mul, abs_of_pos (pow_pos hq _)] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (q^_)]
  exact he.trans (mul_le_mul_of_nonneg_left (rate_mono hc (by omega)) hB.le)
end Collatz.Profile
end
-- Ord.Profile.Suffix
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge
def exactly (i m : ℕ) : ℝ := if m = i then 1 else 0
def chance (n i : ℕ) : ℝ := trial n (fun w => exactly i (ones w))
private theorem after_one (m i : ℕ) : exactly (i+1) (m+1) = exactly i m := by
  simp [exactly]
private theorem no_success (n : ℕ) (x : ℤ) :
    paths n x (fun w _ => exactly 0 (ones w)) = q^n := by
  simpa [noneHit,exactly] using doublings n x (fun _ => 1)
theorem chance_zero (n : ℕ) : chance n 0 = q^n := by
  induction n with
  | zero => simp [chance,trial,exactly,ones]
  | succ n ih =>
    unfold chance at *
    rw [trial]
    have h (m : ℕ) : exactly 0 (m+1) = 0 := by simp [exactly]
    simp only [ones, h, trial_const]
    rw [ih, pow_succ']
    unfold q
    ring
theorem chance_step (n i : ℕ) :
    chance (n+1) (i+1) = q * chance n (i+1) + ordP * chance n i := by
  simp only [chance, trial, ones, after_one, q]
theorem chance_one_pos {n : ℕ} (hn : 0 < n) : 0 < chance n 1 := by
  have hq : 0 < q := ordQ_pos
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chance_step, chance_zero]
    have h : 0 ≤ chance n 1 := by
      by_cases he : n = 0
      · simp [he,chance,trial,ones,exactly]
      exact (ih (by omega)).le
    have := ordP_pos
    positivity
private theorem single_step (n : ℕ) (x : ℤ) :
    paths (n+1) x (fun w _ => exactly 1 (ones w)) =
      q * paths n (2*x) (fun w _ => exactly 1 (ones w)) +
      if 3 ∣ 2*x-1 then q^2 * q^n else 0 := by
  simp only [paths, ones, after_one _ 0, no_success]
theorem single_even (n : ℕ) (x : ℤ) :
    paths (n+n) x (fun w _ => exactly 1 (ones w)) =
      chance (n+n) 1 * (3/2 * live x) := by
  induction n generalizing x with
  | zero => simp [paths, chance, trial, exactly, ones]
  | succ n ih =>
    rw [show n.succ+n.succ = n+n+1+1 by omega, single_step, single_step, ih,
      chance_step, chance_step, chance_zero, chance_zero, pow_succ]
    unfold live q ordP
    rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with hx|hx|hx <;>
      split_ifs <;> first | omega | ring
def pruneError (y : ℤ) : ℝ := live y - 2/3
theorem prune_small {d : ℕ} {B c : ℝ} (hd : 0 < d) (he : Even d)
    (hB : 0 < B) (hc : 0 < c) (hb : BlockBound d B c) :
    Small d c pruneError := by
  have hp := chance_one_pos hd
  have h := rotated_excess hB hc hb (g:=exactly 1)
    (by intro i; unfold exactly; split <;> norm_num) 0
  have hs := h.scale (2/(3*chance d 1)) (by positivity)
  have heq : (fun y : ℤ => 2/(3*chance d 1) * excess d (exactly 1) (2^(0*d)*y)) =
      pruneError := by
    funext y
    simp only [zero_mul, pow_zero, one_mul, excess, pruneError]
    obtain ⟨n,rfl⟩ := he
    rw [single_even]
    change 2/(3*chance (n+n) 1) * (_ - chance (n+n) 1) = _
    field_simp
  exact heq ▸ hs
end Collatz.Profile
end
-- Ord.Profile.Step
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge
def Test (Z : ℕ → ℝ) : Prop := ∀ i, |Z i| ≤ 1
theorem Test.reads {Z : ℕ → ℝ} (hz : Test Z) {d k : ℕ} (hk : d ∣ k) :
    Reads d k (fun w => Z (ones w)) :=
  ⟨fun _ _ => hz _, fun _ _ hu hv h => congrArg Z (visible_ones h hu hv hk)⟩
private theorem short_prefix {F : ℤ → ℝ} {k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x : ℤ, ∀ Z : ℕ → ℝ, Test Z → |observe k x (fun w => Z (ones w)) F| ≤ a)
    (r : ℕ) (x : ℤ) (Z : ℕ → ℝ) (hz : Test Z) :
    |observe (r+k) x (fun w => Z (ones w)) F| ≤ 2^r * a := by
  induction r generalizing x Z with
  | zero => simpa only [zero_add,pow_zero,one_mul] using h x Z hz
  | succ r ih =>
    have h₀ := ih (2*x) Z hz
    have h₁ := ih ((2*x-1)/3) (fun i => Z (i+1)) (fun _ => hz _)
    have hpos : 0 ≤ 2^r * a := by positivity
    unfold observe at *
    rw [Nat.succ_add, paths, pow_succ (2:ℝ) r]
    simp only [ones]
    have hh (u v : ℝ) (hu : |u| ≤ 2^r*a) (hv : |v| ≤ 2^r*a) :
        |q*u+q^2*v| ≤ 2^r*2*a := by
      have hq : 0 ≤ q := ordQ_pos.le
      have hq' : q ≤ 1 := ordQ_le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hq, abs_mul, abs_of_nonneg (sq_nonneg q)]
      have h₁ := (mul_le_of_le_one_left (abs_nonneg u) hq').trans hu
      have h₂ := (mul_le_of_le_one_left (abs_nonneg v) (pow_le_one₀ (n:=2) hq hq')).trans hv
      linarith only [h₁,h₂]
    split
    · exact hh _ _ h₀ h₁
    · simpa using hh _ 0 h₀ (by simpa using hpos)
theorem Small.all_depths {d : ℕ} {c : ℝ} {F : ℤ → ℝ}
    (h : Small d c F) (hd : 0 < d) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ x : ℤ, ∀ Z : ℕ → ℝ, Test Z →
      |observe k x (fun w => Z (ones w)) F| ≤ B * rate (c/2) k := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨2^d * A * Real.exp (c * Real.log (2+(d:ℝ))^2), by positivity, ?_⟩
  intro k x Z hz
  let r := k%d
  let n := k/d
  have hr : r ≤ d := (Nat.mod_lt k hd).le
  have he : r+n*d = k := by rw [Nat.mul_comm n d]; exact Nat.mod_add_div k d
  have hp := rate_pos c (n*d)
  have hb := short_prefix (F:=F) (k:=n*d) (mul_nonneg hA.le hp.le)
    (fun y _ ht => h n y _ (ht.reads (dvd_mul_left _ _))) r x Z hz
  rw [← he]
  refine hb.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
    (mul_le_mul_of_nonneg_left (rate_shift hc d (n*d) r hr) hA.le) (by positivity)
    (by positivity)
end Collatz.Profile
end
-- Ord.OrdinaryBias
noncomputable section
namespace Ordinary
open Collatz.Profile ApplegateLagarias Function MathFind.Bridge
open scoped Classical
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | h+1, y => oddCount h y + if Even (T^[h] y) then 0 else 1
def tally (S : ℤ → Prop) (h j : ℕ) (x : ℤ) : ℕ :=
  {y : ℤ | T^[h] y = x ∧ oddCount h y = j ∧ S y}.ncard
private def starts (S : ℤ → Prop) (n j b : ℕ) (x : ℤ) :=
  {y : ℤ | T^[n] y = x ∧ oddCount n y + b = j ∧ S y}
private theorem split_start (S : ℤ → Prop) (n j b : ℕ) (x : ℤ) :
    (starts S (n+1) j b x).ncard = (starts S n j b (2*x)).ncard +
      if 3 ∣ 2*x-1 then (starts S n j (b+1) ((2*x-1)/3)).ncard else 0 := by
  have inv (y : ℤ) : T y = x ↔ y = 2*x ∨ (3 ∣ 2*x-1 ∧ y = (2*x-1)/3) := by
    simp only [T, Int.even_iff]
    split <;> omega
  have hf (t : ℤ) (k : ℕ) : (starts S n j k t).Finite :=
    (ApplegateLagarias.finite n t).1.subset (fun _ hy => hy.1)
  split
  next hx =>
    have hd : Disjoint (starts S n j b (2*x)) (starts S n j (b+1) ((2*x-1)/3)) := by
      apply Set.disjoint_left.mpr
      rintro y ⟨h, _⟩ ⟨h', _⟩
      omega
    rw [← Set.ncard_union_eq hd (hf _ _) (hf _ _)]
    apply congrArg Set.ncard
    ext y
    simp only [starts,Set.mem_ofPred_eq,Set.mem_union,iterate_succ_apply', inv, hx,
      true_and,oddCount,Int.even_iff]
    by_cases hy : S y <;> simp [hy]; split <;> omega
  next hx =>
    rw [add_zero]
    apply congrArg Set.ncard
    ext y
    simp only [starts,Set.mem_ofPred_eq,iterate_succ_apply',inv,hx, false_and,or_false,
      oddCount,Int.even_iff]
    by_cases hy : S y <;> simp [hy]; split <;> omega
private theorem weighted (S : ℤ → Prop) (n j b : ℕ) (x : ℤ) :
    q^b * paths n x (fun w y => if ones w + b = j ∧ S y then 1 else 0) =
      q^(n+j) * ((starts S n j b x).ncard:ℝ) := by
  induction n generalizing x b with
  | zero =>
    by_cases hs : b = j ∧ S x
    · have e : starts S 0 j b x = {x} := by
        ext y
        simp only [starts,Set.mem_ofPred_eq,iterate_zero_apply,oddCount,zero_add,
          Set.mem_singleton_iff]
        exact and_iff_left_of_imp (fun h => h.symm ▸ hs)
      rw [e]
      simp [paths,ones,hs.1,hs.2]
    · have e : starts S 0 j b x = ∅ := by
        ext y
        simp only [starts,Set.mem_ofPred_eq,iterate_zero_apply,oddCount,zero_add,
          Set.mem_empty_iff_false]
        exact iff_false_intro (fun h => hs (h.1 ▸ h.2))
      rw [e]
      simp [paths,ones,hs]
  | succ n ih =>
    rw [split_start,paths]
    simp only [ones,show ∀ m : ℕ, m+1+b=m+(b+1) by intro;omega]
    have h₀ := ih b (2*x)
    have h₁ := ih (b+1) ((2*x-1)/3)
    rw [pow_succ] at h₁
    rw [show n+1+j=n+j+1 by omega,pow_succ]
    split
    · push_cast
      linear_combination (norm := ring!) q*h₀ + q*h₁
    · push_cast
      linear_combination (norm := ring!) q*h₀
theorem paths_card (S : ℤ → Prop) (n j : ℕ) (x : ℤ) :
    paths n x (fun w y => if ones w = j ∧ S y then 1 else 0) =
      q^(n+j) * (tally S n j x : ℝ) := by
  simpa [tally,starts] using weighted S n j 0 x
theorem comparison [Fact OMA.R_oeis_a391769_R2.H1] :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n j : ℕ) (x : ℤ),
      |((Real.sqrt 21 - 3)/2)^(n+j) *
        ((tally (fun y => 3 ∣ y) n j x:ℝ) - (tally (fun _ => True) n j x:ℝ)/3)| ≤
          K * Real.exp (-c * (Real.log (2+n))^2) := by
  obtain ⟨B,c,hB,hc,hb⟩ := blocks Collatz.Marked.block_settings rfl
  have hd : 0 < (2:ℕ)^60 := by positivity
  have he : Even ((2:ℕ)^60) := even_iff_two_dvd.mpr (dvd_pow_self _ (by decide))
  obtain ⟨K,hK,h⟩ := (prune_small hd he hB hc hb).all_depths hd hc
  refine ⟨K,c/2,hK,by positivity,?_⟩
  intro n j x
  let Z : ℕ → ℝ := fun i => if i=j then 1 else 0
  have ht := h n x Z (by intro i; unfold Z; split <;> norm_num)
  let D : Word → ℤ → ℝ := fun w y => if ones w = j ∧ 3 ∣ y then 1 else 0
  let A : Word → ℤ → ℝ := fun w _ => if ones w = j ∧ True then 1 else 0
  have h₁ : paths n x D = q^(n+j)*(tally (fun y => 3 ∣ y) n j x:ℝ) := by
    rw [← paths_card]
    apply paths_congr
    intro w _ y
    unfold D
    split_ifs <;> rfl
  have h₂ : paths n x A = q^(n+j)*(tally (fun _ => True) n j x:ℝ) := by
    rw [← paths_card]
    apply paths_congr
    intro w _ y
    unfold A
    split_ifs <;> rfl
  have e : observe n x (fun w => Z (ones w)) pruneError =
      1/3 * paths n x A - paths n x D := by
    rw [observe,← paths_mul,← paths_sub]
    apply paths_congr
    intro w _ y
    unfold Z A D pruneError live
    by_cases h₃ : ones w = j <;> by_cases h₄ : 3 ∣ y <;> simp [h₃,h₄] <;> ring
  rw [e,h₁,h₂,show ∀ a b c : ℝ, 1/3*(a*b)-a*c= -(a*(c-b/3)) by intros;ring,abs_neg] at ht
  exact ht
end Ordinary
end
-- Slices
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
theorem qlt : ordQ < 1 := by linarith [ordQ_range.2]
theorem plt : ordP < 1 := by linarith [ordP_le]
theorem pq : ordQ^2 = 3*ordP := by unfold ordP; ring
def cnt (S : ℤ → Prop) : ℝ := ({y : ℤ | S y}.ncard : ℝ)
def allZ (_ : ℤ) : Prop := True
def res (d : ℕ) (a y : ℤ) : Prop := (3:ℤ)^d ∣ y-a
theorem cnt_nonneg (S : ℤ → Prop) : 0 ≤ cnt S := by unfold cnt; positivity
theorem cnt_congr {S R : ℤ → Prop} (e : ∀ y, S y ↔ R y) : cnt S = cnt R :=
  congrArg cnt (funext fun y => propext (e y))
theorem cnt_map {S R : ℤ → Prop} (f : ℤ → ℤ)
    (hi : Injective f) (he : ∀ y, R (f y) ↔ S y)
    (hs : ∀ z, R z → ∃ y, f y = z) : cnt S = cnt R := by
  have e : {z | R z} = f '' {y | S y} := by
    ext z
    constructor
    · intro h
      obtain ⟨y,rfl⟩ := hs z h
      exact ⟨y,(he y).mp h,rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact (he y).mpr h
  unfold cnt
  rw [e,Set.ncard_image_of_injective _ hi]
theorem cnt_sum {S R : ℤ → Prop} (hs : {y | S y}.Finite) (hr : {y | R y}.Finite)
    (hd : ∀ y, S y → R y → False) :
    cnt (fun y => S y ∨ R y) = cnt S + cnt R := by
  have h : Disjoint {y | S y} {y | R y} := Set.disjoint_left.mpr (fun {y} => hd y)
  unfold cnt
  rw [← Nat.cast_add, ← Set.ncard_union_eq h hs hr]
  rfl
theorem cnt_evenOdd {S : ℤ → Prop} (hs : {y | S y}.Finite) :
    cnt S = cnt (fun z => S (2*z)) + cnt (fun z => S (2*z+1)) := by
  have he : cnt (fun z => S (2*z)) = cnt (fun y => S y ∧ y%2=0) :=
    cnt_map (fun z => 2*z) (by intro a b e; dsimp at e; omega) (fun z => by simp)
      (fun y h => ⟨y/2,by omega⟩)
  have ho : cnt (fun z => S (2*z+1)) = cnt (fun y => S y ∧ y%2=1) :=
    cnt_map (fun z => 2*z+1) (by intro a b e; dsimp at e; omega)
      (fun z => and_iff_left (by omega)) (fun y h => ⟨y/2,by omega⟩)
  rw [he,ho,← cnt_sum (hs.subset fun _ h => h.1) (hs.subset fun _ h => h.1)
    (fun _ h e => by omega)]
  exact cnt_congr fun y => by by_cases h : S y <;> simp [h]; omega
def cost (h : ℕ) (y : ℤ) := h + oddCount h y
theorem cost_bounds (h : ℕ) (y : ℤ) : h ≤ cost h y ∧ cost h y ≤ 2*h := by
  induction h with
  | zero => simp [cost,oddCount]
  | succ h ih => unfold cost at *; rw [oddCount]; split <;> omega
theorem cost_inc (h : ℕ) (y : ℤ) :
    cost (h+1) y = cost h y + if Even (T^[h] y) then 1 else 2 := by
  unfold cost
  rw [oddCount]
  split <;> omega
theorem cost_strict (y : ℤ) : StrictMono (fun h => cost h y) := by
  apply strictMono_nat_of_lt_succ
  intro h
  simp only [cost_inc]
  split <;> omega
theorem cost_first (h : ℕ) (y : ℤ) :
    cost (h+1) y = cost h (T y) + if Even y then 1 else 2 := by
  induction h with
  | zero => by_cases e : Even y <;> simp [cost,oddCount,e]
  | succ h ih =>
    rw [cost_inc,iterate_succ_apply,ih,cost_inc h (T y)]
    omega
theorem translate (h : ℕ) (y t : ℤ) :
    cost h (y+2^h*t) = cost h y ∧
    T^[h] (y+2^h*t) = T^[h] y + 3^(oddCount h y)*t := by
  induction h generalizing t with
  | zero => simp [cost,oddCount]
  | succ h ih =>
    obtain ⟨ha,hb⟩ := ih (2*t)
    rw [pow_succ, mul_assoc, cost_inc, cost_inc h y, ha,
      iterate_succ_apply',iterate_succ_apply',hb,oddCount]
    rw [← mul_assoc, mul_right_comm, mul_comm _ (2:ℤ)]
    have he : Even (T^[h] y + 2*(3^oddCount h y*t)) ↔ Even (T^[h] y) := by
      simp [Int.even_iff]
    generalize T^[h] y = z at he ⊢
    unfold T
    simp only [he]
    by_cases hy : Even z
    · simp only [hy, ite_true, add_zero, true_and]; omega
    · simp only [hy, ite_false, pow_succ,true_and]
      rw [mul_right_comm ((3:ℤ)^_) 3]
      omega
def cell (h k : ℕ) (x y : ℤ) := T^[h] y=x ∧ cost h y=k
def A (h k : ℕ) (x : ℤ) (S : ℤ → Prop) : ℝ :=
  ordQ^k * cnt (fun y => cell h k x y ∧ S y)
theorem cell_fin (h k : ℕ) (x : ℤ) : {y | cell h k x y}.Finite :=
  (ApplegateLagarias.finite h x).1.subset (fun _ h => h.1)
theorem empty_A {h k : ℕ} (he : k<h ∨ 2*h<k) (x : ℤ) (S : ℤ → Prop) :
    A h k x S = 0 := by
  have e : {y | cell h k x y ∧ S y} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq,cell,Set.notMem_empty,iff_false]
    have := cost_bounds h y
    omega
  simp [A,cnt,e]
theorem A_shift (h k : ℕ) (x t : ℤ) (S R : ℤ → Prop)
    (he : ∀ y, R (y+2^h*t) ↔ S y) :
    A h k x S = A h k (x+3^(k-h)*t) R := by
  unfold A
  congr 1
  apply cnt_map (fun y => y+2^h*t) (by intro a b e; dsimp at e; omega) _ (fun z _ => ⟨z-2^h*t,by ring⟩)
  intro y
  obtain ⟨ha,hb⟩ := translate h y t
  simp only [cell,ha,hb,he]
  by_cases hc : cost h y = k
  · rw [show k-h=oddCount h y by unfold cost at hc; omega]
    simp
  · simp [hc]
theorem res_translate (h d : ℕ) (a b : ℤ) :
    ∃ t : ℤ, ∀ y : ℤ, res d b (y+2^h*t) ↔ res d a y := by
  have hg : Int.gcd ((2:ℤ)^h) (3^d) = 1 := by
    rw [Int.gcd,Int.natAbs_pow,Int.natAbs_pow]
    exact Nat.Coprime.pow h d (by decide : Nat.Coprime 2 3)
  obtain ⟨u,v,e⟩ : IsCoprime ((2:ℤ)^h) (3^d) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr hg
  refine ⟨u*(b-a),fun y => ?_⟩
  have he : y+2^h*(u*(b-a))-b = (y-a)+3^d*(-v*(b-a)) := by
    linear_combination (b-a)*e
  unfold res
  rw [he,dvd_add_left (dvd_mul_right _ _)]
theorem error_shift (h k d : ℕ) (x a b : ℤ) :
    ∃ z, A h k x (res d a) = A h k z (res d b) ∧
      A h k x allZ = A h k z allZ := by
  obtain ⟨t,ht⟩ := res_translate h d a b
  exact ⟨_, A_shift h k x t _ _ ht, A_shift h k x t _ _ (fun _ => Iff.rfl)⟩
end Ordinary
end
-- Classes
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
open Collatz.Profile
theorem Te (z : ℤ) : T (2*z) = z := by simp [T]
theorem To (z : ℤ) : T (2*z+1) = 3*z+2 := by
  simp only [T,Int.even_iff]
  split <;> omega
theorem ce (h k : ℕ) (x z : ℤ) : cell (h+1) (k+1) x (2*z) ↔ cell h k x z := by
  simp [cell,iterate_succ_apply,cost_first,Te]
theorem co (h k : ℕ) (x z : ℤ) : cell (h+1) (k+2) x (2*z+1) ↔ cell h k x (3*z+2) := by
  have he : ¬ Even (2*z+1) := by rw [Int.even_iff]; omega
  simp only [cell,iterate_succ_apply,cost_first,To,he,ite_false,Nat.add_right_cancel_iff]
theorem splitA (h k : ℕ) (x : ℤ) (S U V : ℤ → Prop)
    (e : ∀ z, S (2*z) ↔ U z) (o : ∀ z, S (2*z+1) ↔ V (3*z+2))
    (v : ∀ y, V y → y%3=2) :
    A (h+1) (k+2) x S = ordQ*A h (k+1) x U + ordQ^2*A h k x V := by
  have hf : {y | cell (h+1) (k+2) x y ∧ S y}.Finite :=
    (cell_fin _ _ _).subset (fun _ h => h.1)
  have ho : cnt (fun z => cell (h+1) (k+2) x (2*z+1) ∧ S (2*z+1)) =
      cnt (fun y => cell h k x y ∧ V y) := by
    apply cnt_map (fun z => 3*z+2) (by intro a b he; dsimp at he; omega)
    · intro z; simp only [co,o]
    · intro y hy; have := v y hy.2; exact ⟨y/3,by omega⟩
  unfold A
  rw [cnt_evenOdd hf,ho,pow_succ ordQ (k+1),pow_succ]
  simp only [ce h (k+1), e]
  ring
theorem stepA (h k : ℕ) (x : ℤ) :
    A (h+1) (k+2) x allZ = ordQ*A h (k+1) x allZ + ordQ^2*A h k x (res 1 2) :=
  splitA _ _ _ _ _ _ (fun _ => Iff.rfl)
    (fun z => by simp [allZ,res])
    (fun y hy => by simp only [res,pow_one] at hy; omega)
theorem cut_two (d : ℕ) (z : ℤ) : (3:ℤ)^d ∣ 2*z ↔ (3:ℤ)^d ∣ z := by
  obtain ⟨b,hb⟩ := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow (n:=d)
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨z-b*t,?_⟩
    linear_combination -b*ht - z*hb
  · exact fun h => dvd_mul_of_dvd_right h _
theorem liftA (h k d : ℕ) (x : ℤ) :
    ∃ a, A (h+1) (k+2) x (res d 1) =
      ordQ*A h (k+1) x (res d a) + ordQ^2*A h k x (res (d+1) 2) := by
  obtain ⟨b,hb⟩ := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow (n:=d)
  refine ⟨b+1,splitA _ _ _ _ _ _ ?_ ?_ ?_⟩
  · intro z
    unfold res
    rw [show 2*z-1=2*(z-(b+1))+3^d by omega,dvd_add_self_right,cut_two]
  · intro z
    unfold res
    rw [add_sub_cancel_right,add_sub_cancel_right,pow_succ',cut_two,
      mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)]
  · intro y hy
    have ht : (3:ℤ) ∣ y-2 := dvd_trans (dvd_pow_self _ (by omega : d+1≠0)) hy
    omega
def Bias (d : ℕ) (K c : ℝ) : Prop :=
  ∀ h k x a, |(3:ℝ)^d * A h k x (res d a) - A h k x allZ| ≤ K * rate c h
theorem first_bias [Fact OMA.R_oeis_a391769_R2.H1] : ∃ K c : ℝ, 0<K ∧ 0<c ∧ Bias 1 K c := by
  obtain ⟨K,c,hK,hc,H⟩ := comparison
  refine ⟨3*K,c,by positivity,hc,?_⟩
  intro h k x a
  obtain ⟨z,e,f⟩ := error_shift h k 1 x a 0
  rw [e,f,pow_one]
  by_cases hh : k<h
  · rw [empty_A (.inl hh), empty_A (.inl hh),mul_zero,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (rate_pos _ _).le
  have eq (S : ℤ → Prop) : A h k z S = ordQ^k * (tally S h (k-h) z:ℝ) := by
    unfold A cnt tally
    congr 3
    ext y
    simp only [Set.mem_ofPred_eq,cell,cost,and_assoc]
    rw [show h + oddCount h y = k ↔ oddCount h y = k - h by omega]
  rw [eq,eq,show res 1 0 = (fun y => 3 ∣ y) by funext y; simp [res]]
  have ht := H h (k-h) z
  rw [Nat.add_sub_of_le (by omega : h ≤ k)] at ht
  change |ordQ^k * ((tally _ h _ z:ℝ) - (tally allZ h _ z:ℝ)/3)| ≤ K * rate c h at ht
  rw [abs_le] at ht ⊢
  constructor <;> linarith
theorem bias_next {L K c : ℝ} (l : Bias 1 L c) (hK : 0<K) (hc : 0<c)
    (d : ℕ) (b : Bias d K c) : Bias (d+1) (L+12*K) c := by
  intro h k x a
  obtain ⟨z,e,f⟩ := error_shift h k (d+1) x a 2
  obtain ⟨r,hr⟩ := liftA h k d z
  rw [e,f,pow_succ]
  have h1 := l h k z 2
  rw [pow_one] at h1
  have h2 := b (h+1) (k+2) z 1
  rw [hr,stepA] at h2
  have h3 := b h (k+1) z r
  have est : |(3:ℝ)^d*(ordQ*A h (k+1) z (res d r)+ordQ^2*A h k z (res (d+1) 2))-
      (ordQ*A h (k+1) z allZ+ordQ^2*A h k z (res 1 2))| ≤ K*rate c h :=
    h2.trans (mul_le_mul_of_nonneg_left (rate_mono hc (by omega)) hK.le)
  have hh := abs_le.mp est
  have hf := abs_le.mp h3
  have hg := abs_le.mp h1
  have hq := ordQ_pos
  have hsum : 3*(1+ordQ) ≤ 12*ordQ^2 := by nlinarith [ordQ_range.1]
  have ht := mul_le_mul_of_nonneg_right hsum (mul_nonneg hK.le (rate_pos c h).le)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [ht,hh.1,mul_le_mul_of_nonneg_left hf.2 hq.le,
      mul_le_mul_of_nonneg_left hg.1 (sq_nonneg ordQ)]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [ht,hh.2,mul_le_mul_of_nonneg_left hf.1 hq.le,
      mul_le_mul_of_nonneg_left hg.2 (sq_nonneg ordQ)]
theorem bias [Fact OMA.R_oeis_a391769_R2.H1] (d : ℕ) : ∃ K c : ℝ, 0<K ∧ 0<c ∧ Bias d K c := by
  obtain ⟨L,c,hL,hc,hl⟩ := first_bias
  suffices hh : ∀ i, ∃ K : ℝ, 0<K ∧ Bias i K c by
    obtain ⟨K,hK,h⟩ := hh d
    exact ⟨K,c,hK,hc,h⟩
  intro i
  induction i with
  | zero =>
    refine ⟨L,hL,?_⟩
    intro h k x a
    rw [show res 0 a = allZ by funext y; simp [res,allZ],pow_zero,one_mul,sub_self,abs_zero]
    exact mul_nonneg hL.le (rate_pos _ _).le
  | succ i hi =>
    obtain ⟨K,hK,b⟩ := hi
    exact ⟨L+12*K,by positivity,bias_next hl hK hc i b⟩
end Ordinary
end
-- Level
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
open Collatz.Profile
def layer (k : ℕ) (x y : ℤ) : Prop := ∃ h, cell h k x y
def mass (k : ℕ) (x : ℤ) (S : ℤ → Prop) : ℝ :=
  ordQ^k * cnt (fun y => layer k x y ∧ S y)
def Z (k : ℕ) (x : ℤ) := mass k x allZ
theorem layer_fin (k : ℕ) (x : ℤ) : {y | layer k x y}.Finite := by
  apply ((range (k+1)).finite_toSet.biUnion (t:=fun h => {y | cell h k x y})
    (fun i _ => cell_fin i k x)).subset
  rintro y ⟨h,he⟩
  have hc := he.2
  have := cost_bounds h y
  exact Set.mem_biUnion (mem_range.mpr (by omega : h < k+1)) he
theorem mass_sum (k n : ℕ) (x : ℤ) (S : ℤ → Prop) (hn : k<n) :
    mass k x S = ∑ h ∈ range n, A h k x S := by
  let F (i : ℕ) (y : ℤ) := (∃ h < i, cell h k x y) ∧ S y
  have aux (i : ℕ) : ordQ^k * cnt (F i) = ∑ h ∈ range i, A h k x S := by
    induction i with
    | zero => simp [F,cnt]
    | succ i ih =>
      have he : F (i+1) = fun y => F i y ∨ (cell i k x y ∧ S y) := by
        funext y
        apply propext
        change ((∃ h < i+1, cell h k x y) ∧ S y) ↔ _
        rw [Nat.exists_lt_succ_right]
        exact or_and_right
      have hf : {y | F i y}.Finite := (layer_fin k x).subset (by
        rintro y ⟨⟨j,_,e⟩,_⟩; exact ⟨j,e⟩)
      have hd : ∀ y, F i y → (cell i k x y ∧ S y) → False := by
        rintro y ⟨⟨j,hj,e⟩,_⟩ ⟨f,_⟩
        exact (cost_strict y hj).ne (e.2.trans f.2.symm)
      rw [sum_range_succ,he,cnt_sum hf ((cell_fin _ _ _).subset fun _ h => h.1) hd,mul_add,ih]
      rfl
  rw [← aux]
  unfold mass
  congr 1
  apply cnt_congr
  intro y
  constructor
  · rintro ⟨⟨j,hj⟩,hy⟩
    have he := hj.2
    have := cost_bounds j y
    exact ⟨⟨j,by omega,hj⟩,hy⟩
  · rintro ⟨⟨j,_,hj⟩,hy⟩; exact ⟨⟨j,hj⟩,hy⟩
theorem diag_bias [Fact OMA.R_oeis_a391769_R2.H1] (d : ℕ) : ∃ K c : ℝ, 0<K ∧ 0<c ∧ ∀ k x a,
    |(3:ℝ)^d * mass k x (res d a) - Z k x| ≤ K * rate c k := by
  obtain ⟨K,c,hK,hc,b⟩ := bias d
  let D := Real.exp (c * Real.log 2 ^ 2)
  have hd : 0<D := Real.exp_pos _
  refine ⟨K*D*Real.exp ((1:ℝ)^2/(2*(c/2))),c/2/2,by positivity,by positivity,?_⟩
  intro k x a
  unfold Z
  rw [mass_sum k (k+1) _ _ (by omega),mass_sum k (k+1) _ _ (by omega),mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ range (k+1), K * (D * rate (c/2) k))
  · refine sum_le_sum (fun h _ => ?_)
    by_cases e : 2*h<k
    · rw [empty_A (.inr e),empty_A (.inr e),mul_zero,sub_self,abs_zero]
      have := rate_pos (c/2) k
      positivity
    apply (b h k x a).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    have hl := Real.log_le_log (by positivity : 0 < 2+(k:ℝ))
      (show 2+(k:ℝ) ≤ 2*(2+h) by have := (Nat.cast_le (α:=ℝ)).mpr (le_of_not_gt e); push_cast at this; linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    have hp := Real.log_nonneg (show 1 ≤ 2+(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have hs : Real.log (2+(k:ℝ))^2 ≤ 2*(Real.log 2^2 + Real.log (2+(h:ℝ))^2) := by
      nlinarith [sq_nonneg (Real.log 2-Real.log (2+(h:ℝ)))]
    unfold D rate
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hs hc.le]
  · simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have ht := rate_weight (show 0<c/2 by positivity) 1 k
    rw [pow_one,Nat.cast_one] at ht
    have hu := mul_le_mul_of_nonneg_left ht (mul_nonneg hK.le hd.le)
    have hv := rate_pos (c/2) k
    linarith only [hu,show 0<K*D*rate (c/2) k by positivity]
theorem recur (k : ℕ) (x : ℤ) :
    Z (k+2) x = ordQ*Z (k+1) x + ordQ^2 * mass k x (res 1 2) := by
  unfold Z
  rw [mass_sum _ (k+2+1) _ _ (by omega),sum_range_succ',empty_A (.inr (by omega)),
    add_zero,mass_sum (k+1) (k+2) _ _ (by omega),mass_sum k (k+2) _ _ (by omega),
    mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun h _ => stepA h k x
theorem Zpos (k : ℕ) (x : ℤ) : 0 ≤ Z k x :=
  mul_nonneg (pow_nonneg ordQ_pos.le _) (cnt_nonneg _)
theorem zero_layer (x y : ℤ) : layer 0 x y ↔ y=x := by
  constructor
  · rintro ⟨h,e⟩
    have hc := e.2
    have := cost_bounds h y
    obtain rfl : h=0 := by omega
    exact e.1
  · intro hy; exact ⟨0,hy,by simp [cost,oddCount]⟩
theorem Zzero (x : ℤ) : Z 0 x = 1 := by simp [Z,mass,cnt,zero_layer,allZ]
theorem by_root (k : ℕ) (x y : ℤ) : layer (k+1) x y ↔
    layer k (2*x) y ∨ (3 ∣ 2*x-1 ∧ ∃ i, k=i+1 ∧ layer i ((2*x-1)/3) y) := by
  have iv (z : ℤ) : T z=x ↔ (Even z ∧ z=2*x) ∨ (¬Even z ∧ 3∣2*x-1 ∧ z=(2*x-1)/3) := by
    simp only [T,Int.even_iff]; split <;> omega
  constructor
  · rintro ⟨_|h,he,hc⟩
    · simp [cost,oddCount] at hc
    rw [iterate_succ_apply',iv] at he
    rw [cost_inc] at hc
    rcases he with ⟨he,hz⟩|⟨he,hd,hz⟩
    · simp only [he,ite_true] at hc
      exact .inl ⟨h,hz,by omega⟩
    · simp only [he,ite_false] at hc
      exact .inr ⟨hd,cost h y,by omega,h,hz,rfl⟩
  · rintro (⟨h,he,hc⟩|⟨hd,i,hi,h,he,hc⟩)
    · exact ⟨h+1,by rw [iterate_succ_apply',he,Te],by simp [cost_inc,he,hc]⟩
    · have hn : ¬Even ((2*x-1)/3) := by rw [Int.even_iff]; omega
      exact ⟨h+1,by rw [iterate_succ_apply',iv]; exact .inr ⟨he.symm ▸ hn,hd,he⟩,
        by simp [cost_inc,he,hn,hc,hi]⟩
theorem Zfirst (x : ℤ) : Z 1 x = ordQ := by
  have e (y : ℤ) : layer 1 x y ↔ y=2*x := by rw [by_root 0]; simp [zero_layer]
  simp [Z,mass,cnt,e,allZ]
theorem Zroot (k : ℕ) (x : ℤ) :
    Z (k+2) x = ordQ*Z (k+1) (2*x) + if 3∣2*x-1 then ordQ^2*Z k ((2*x-1)/3) else 0 := by
  have eq (n : ℕ) (z : ℤ) : Z n z = ordQ^n * cnt (layer n z) := by simp [Z,mass,allZ]
  have he : layer (k+2) x = fun y => layer (k+1) (2*x) y ∨ (3∣2*x-1 ∧ layer k ((2*x-1)/3) y) := by
    funext y; apply propext; rw [by_root]; simp
  rw [eq,eq,eq,he,pow_succ ordQ (k+1)]
  by_cases ht : 3∣2*x-1
  · have hd : ∀ y, layer (k+1) (2*x) y → layer k ((2*x-1)/3) y → False := by
      rintro y ⟨h,he,hc⟩ ⟨i,hi,hk⟩
      have h1 : cost (h+1) y = k+2 := by simp [cost_inc,he,hc]
      have h2 : cost (i+1) y = k+2 := by
        have hn : ¬Even ((2*x-1)/3) := by rw [Int.even_iff]; omega
        simp [cost_inc,hi,hn,hk]
      have heq : h=i := Nat.succ.inj ((cost_strict y).injective (h1.trans h2.symm))
      subst i; omega
    simp only [ht,true_and,ite_true]
    rw [cnt_sum (layer_fin _ _) (layer_fin _ _) hd,pow_succ]
    ring
  · simp [ht]; ring
end Ordinary
end
-- Positive
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
open Collatz.Profile
def sample : ℕ → (ℤ → ℝ) → ℝ
  | 0,f => f 0
  | n+1,f => sample n (fun t => (f (3*t)+f (3*t+1)+f (3*t+2))/3)
theorem sample_lin (n : ℕ) (f g : ℤ → ℝ) (a b : ℝ) :
    sample n (fun t => a*f t + b*g t) = a*sample n f + b*sample n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sample]
    rw [← ih]
    congr 1; funext t; ring
theorem sample_lower (n : ℕ) (f : ℤ → ℝ) (a : ℝ) (h : ∀ t, f t < a) : sample n f < a := by
  induction n generalizing f with
  | zero => exact h 0
  | succ n ih =>
    rw [sample]
    apply ih
    exact fun t => by linarith [h (3*t),h (3*t+1),h (3*t+2)]
theorem sample_ge (k n : ℕ) (x a : ℤ) (ha : ¬ 3 ∣ a) (hn : k ≤ n) :
    ordQ ≤ sample n (fun t => Z k (a*t+x)) := by
  induction k using Nat.twoStepInduction generalizing n x a with
  | zero =>
    induction n with
    | zero => rw [sample,Zzero]; exact qlt.le
    | succ n ih =>
      rw [sample]
      simpa [Zzero,show ((1:ℝ)+1+1)/3=1 by norm_num] using (ih (by omega))
  | one =>
    induction n with
    | zero => omega
    | succ n ih =>
      rw [sample]
      have aux (m : ℕ) : sample m (fun _ => ordQ) = ordQ := by
        induction m with
        | zero => rfl
        | succ m im => rw [sample,show (ordQ+ordQ+ordQ)/3=ordQ by ring,im]
      simp only [Zfirst,show (ordQ+ordQ+ordQ)/3=ordQ by ring,aux,le_refl]
  | more k ih ih' =>
    cases n with
    | zero => omega
    | succ n =>
      let f : ℤ → ℝ := fun t => Z (k+1) (2*a*t+2*x)
      let g : ℤ → ℝ := fun t => if 3∣2*(a*t+x)-1 then Z k ((2*(a*t+x)-1)/3) else 0
      have eq : (fun t => Z (k+2) (a*t+x)) = fun t => ordQ*f t + ordQ^2*g t := by
        funext t; rw [Zroot]; unfold f g
        rw [show 2*(a*t+x)=2*a*t+2*x by ring]
        split <;> ring
      rw [eq,sample_lin]
      have ha' : ¬ 3 ∣ 2*a := by omega
      have hf : ordQ ≤ sample (n+1) f := ih' _ _ _ ha' (by omega)
      have hg : (1/3:ℝ)*ordQ ≤ sample (n+1) g := by
        rw [sample]
        have hh : ∃ r : ℤ, ∀ t, g (3*t)+g (3*t+1)+g (3*t+2)=Z k (2*a*t+r) := by
          have hu (t i : ℤ) : g (3*t+i)=
              if 3∣2*(a*i+x)-1 then Z k (2*a*t+(2*(a*i+x)-1)/3) else 0 := by
            unfold g
            rw [show 2*(a*(3*t+i)+x)-1 = 2*(a*i+x)-1+3*(2*a*t) by ring]
            have e : 3∣2*(a*i+x)-1+3*(2*a*t) ↔ 3∣2*(a*i+x)-1 := by omega
            simp only [e,show (2*(a*i+x)-1+3*(2*a*t))/3=2*a*t+(2*(a*i+x)-1)/3 by omega]
          by_cases h : 3∣2*x-1
          · refine ⟨(2*x-1)/3,fun t => ?_⟩
            have h0 := hu t 0
            simp only [add_zero,mul_zero,zero_add] at h0
            rw [h0,hu,hu,mul_one,mul_two]
            split_ifs <;> first | omega | simp
          · by_cases h1 : 3∣2*(a+x)-1
            · refine ⟨(2*(a+x)-1)/3,fun t => ?_⟩
              have h0 := hu t 0
              simp only [add_zero,mul_zero,zero_add] at h0
              rw [h0,hu,hu,mul_one,mul_two]
              split_ifs <;> first | omega | simp
            · refine ⟨(2*(a*2+x)-1)/3,fun t => ?_⟩
              have h0 := hu t 0
              simp only [add_zero,mul_zero,zero_add] at h0
              rw [h0,hu,hu,mul_one,mul_two]
              have hh : 3 ∣ 2*(a+a+x)-1 := by
                have h3 : a%3=1 ∨ a%3=2 := by omega
                have h4 : x%3=0 ∨ x%3=1 := by omega
                rcases h3 with e|e <;> rcases h4 with f|f <;> omega
              simp [h,h1,hh]
        obtain ⟨r,hr⟩ := hh
        simp only [hr]
        have ht := sample_lin n (fun t => Z k (2*a*t+r)) (fun _ => 0) (1/3) 0
        simp only [zero_mul,add_zero,one_div,inv_mul_eq_div] at ht
        rw [ht]
        linarith [ih n r _ ha' (by omega)]
      have hu : ordQ*ordQ+ordQ^2*(1/3*ordQ)=ordQ := by
        have he := ord_add
        unfold ordP at he
        linear_combination ordQ*he
      calc
        ordQ = _ := hu.symm
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hf ordQ_pos.le)
          (mul_le_mul_of_nonneg_left hg (sq_nonneg ordQ))
theorem Zperiod (k : ℕ) (x z : ℤ) (he : x ≡ z [ZMOD (3:ℤ)^k]) : Z k x = Z k z := by
  unfold Z
  rw [mass_sum _ (k+1) _ _ (by omega),mass_sum _ (k+1) _ _ (by omega)]
  refine sum_congr rfl (fun h _ => ?_)
  obtain ⟨t,ht⟩ := (he.of_dvd (pow_dvd_pow _ (Nat.sub_le k h))).dvd
  have H := A_shift h k x t allZ allZ (fun _ => Iff.rfl)
  rwa [show x+3^(k-h)*t=z by omega] at H
def W (k : ℕ) (x : ℤ) := Z (k+1) x + ordP*Z k x
theorem uniformW [Fact OMA.R_oeis_a391769_R2.H1] :
    ∃ f : ℤ → ℝ, ∃ B c : ℝ, 0<B ∧ 0<c ∧ (∀ x, Tendsto (fun k => W k x) atTop (𝓝 (f x))) ∧
      ∀ k x, |W k x - f x| ≤ B*rate c k := by
  obtain ⟨K,c,hK,hc,H⟩ := diag_bias 1
  have ht : ∀ k x, |W (k+1) x - W k x| ≤ ordP*K*rate c k := by
    intro k x
    have he : W (k+1) x - W k x = ordP*(3*mass k x (res 1 2)-Z k x) := by
      unfold W
      rw [recur,pq]
      linear_combination Z (k+1) x * ord_add
    rw [he,abs_mul,abs_of_pos ordP_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using H k x 2) ordP_pos.le
  obtain ⟨f,B,hB,hf,h⟩ := limit_of_steps W (mul_pos ordP_pos hK) hc ht
  exact ⟨f,B,c/2,hB,by positivity,hf,h⟩
theorem factor4 (k : ℕ) (x : ℤ) : ordQ*Z k (2*x) ≤ Z (k+1) x := by
  cases k with
  | zero => simp [Zzero,Zfirst]
  | succ k =>
    rw [Zroot]
    apply le_add_of_nonneg_right
    split
    · exact mul_nonneg (sq_nonneg _) (Zpos _ _)
    · exact le_rfl
theorem at_four [Fact OMA.R_oeis_a391769_R2.H1] : ∃ s : ℝ, 0<s ∧ Tendsto (fun k => W k 4) atTop (𝓝 s) := by
  obtain ⟨f,B,c,_,hc,hf,H⟩ := uniformW
  have hstep (x : ℤ) : ordQ*f (2*x) ≤ f x := by
    refine le_of_tendsto_of_tendsto' ((hf (2*x)).const_mul ordQ)
      ((hf x).comp (tendsto_add_atTop_nat 1)) ?_
    intro k
    change ordQ*W k (2*x) ≤ W (k+1) x
    unfold W
    linarith only [factor4 (k+1) x,mul_le_mul_of_nonneg_left (factor4 k x) ordP_pos.le]
  have hu (x : ℤ) (hx : 3 ∣ x) : f x = 0 := by
    have he (k : ℕ) (y : ℤ) (hy : 3 ∣ y) : Z k y = ordQ^k := by
      induction k using Nat.twoStepInduction generalizing y with
      | zero => simp [Zzero]
      | one => simp [Zfirst]
      | more k _ ih => rw [Zroot,ih _ (by omega),pow_succ' ordQ (k+1)]; simp [show ¬3∣2*y-1 by omega]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ordQ_pos.le qlt
    have hl := (ht.comp (tendsto_add_atTop_nat 1)).add (ht.const_mul ordP)
    simp only [Function.comp_def,mul_zero,add_zero] at hl
    exact tendsto_nhds_unique (hf x) (by simpa only [W,he _ x hx] using hl)
  have hr := (rate_zero hc).const_mul B
  rw [mul_zero] at hr
  obtain ⟨k,hk⟩ := (hr.eventually (gt_mem_nhds (half_pos ordQ_pos))).exists
  have hm : ∃ x : ℤ, ordQ ≤ Z (k+1) x := by
    by_contra! h
    exact (sample_ge (k+1) (k+1) 0 1 (by decide) le_rfl).not_gt
      (sample_lower _ _ _ (fun t => h _))
  obtain ⟨x,hx⟩ := hm
  have hp : ordQ ≤ W k x := hx.trans (le_add_of_nonneg_right (mul_nonneg ordP_pos.le (Zpos _ _)))
  have hunit : ¬ 3 ∣ x := by
    intro h
    have h1 := (abs_le.mp (H k x)).2
    rw [hu x h] at h1
    linarith [ordQ_pos]
  obtain ⟨e,eb,he⟩ := Ternary.Critical.bounded_doubling (k+1) ⟨4,by decide⟩ ⟨x,hunit⟩
  rw [Ternary.Critical.double_iterate] at he
  change 2^e*4 ≡ x [ZMOD (3:ℤ)^(k+1)] at he
  have heq : W k (2^e*4) = W k x := by
    unfold W
    rw [Zperiod _ _ _ he,Zperiod k _ x (he.of_dvd (pow_dvd_pow _ (by omega)))]
  have hv : 0 < f (2^e*4) := by
    have h1 := (abs_le.mp (H k (2^e*4))).2
    rw [heq] at h1
    linarith [ordQ_pos]
  refine ⟨f 4,?_,hf 4⟩
  clear he heq eb
  induction e with
  | zero => simpa using hv
  | succ e ih =>
    rw [pow_succ',mul_assoc] at hv
    exact ih ((mul_pos ordQ_pos hv).trans_le (hstep _))
end Ordinary
end
-- ClockLimit
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
open Collatz.Profile
theorem contract {u : ℕ → ℝ} {r a : ℝ} (hr : |r|<1)
    (h : Tendsto (fun n => u (n+1)-r*u n) atTop (𝓝 (a-r*a))) :
    Tendsto u atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h ((1-|r|)*(ε/2)) (by
    exact mul_pos (sub_pos.mpr hr) (half_pos he))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr
  have hs := ht.mul_const |u N-a|
  rw [zero_mul] at hs
  have hb (i : ℕ) : |u (N+i)-a| ≤ ε/2+|r|^i*|u N-a| := by
    induction i with
    | zero => simp; positivity
    | succ i ih =>
      have hv := hN (N+i) (by omega)
      rw [Real.dist_eq] at hv
      have hu := mul_le_mul_of_nonneg_left ih (abs_nonneg r)
      rw [← abs_mul] at hu
      rw [Nat.add_succ,pow_succ]
      have hh := abs_le.mp hu
      have hh' := abs_lt.mp hv
      apply abs_le.mpr
      constructor <;> linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hs.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N+M,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show N≤n by omega)
  rw [Real.dist_eq]
  linarith [hb i, hM i (by omega)]
theorem root_limit [Fact OMA.R_oeis_a391769_R2.H1] : ∃ v : ℝ, 0<v ∧ Tendsto (fun k => Z k 4) atTop (𝓝 v) := by
  obtain ⟨s,hs,h⟩ := at_four
  have := ordP_pos
  refine ⟨s/(1+ordP),by positivity,contract (r:= -ordP) ?_ ?_⟩
  · rw [abs_neg,abs_of_pos ordP_pos]; exact plt
  · rw [show s/(1+ordP)- -ordP*(s/(1+ordP))=s by field_simp; ring]
    simpa only [W, neg_mul,sub_neg_eq_add] using h
theorem class_limit [Fact OMA.R_oeis_a391769_R2.H1] {v : ℝ} (h : Tendsto (fun k => Z k 4) atTop (𝓝 v)) (d : ℕ) (a : ℤ) :
    Tendsto (fun k => mass k 4 (res d a)) atTop (𝓝 (v/3^d)) := by
  obtain ⟨B,c,_,hc,hh⟩ := diag_bias d
  have ht := (rate_zero hc).const_mul B
  rw [mul_zero] at ht
  have hz : Tendsto (fun k => (3:ℝ)^d * mass k 4 (res d a)) atTop (𝓝 v) := by
    have hl := h.sub ht
    have hu := h.add ht
    rw [sub_zero] at hl
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · intro k; dsimp; linarith [(abs_le.mp (hh k 4 a)).1]
    · intro k; dsimp; linarith [(abs_le.mp (hh k 4 a)).2]
  simpa using hz.div_const ((3:ℝ)^d)
end Ordinary
end
-- Visits
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
def C (y : ℤ) := if y%2=0 then y/2 else 3*y+1
def first (n : ℕ) (y : ℤ) : Prop := C^[n] y=1 ∧ ∀ i<n, C^[i] y ≠ 1
def ball (n : ℕ) (y : ℤ) : Prop := ∃ i≤n, C^[i] y=1
theorem ball_pos {n : ℕ} {y : ℤ} (h : ball n y) : 0<y := by
  obtain ⟨i,hi,e⟩ := h
  clear hi
  induction i generalizing y with
  | zero => simp at e; omega
  | succ i ih =>
    rw [iterate_succ_apply] at e
    have := ih e
    unfold C at this; split at this <;> omega
theorem first_zero (y : ℤ) : first 0 y ↔ y=1 := by simp [first]
theorem first_step (n : ℕ) (y : ℤ) : first (n+1) y ↔ y≠1 ∧ first n (C y) := by
  unfold first
  rw [iterate_succ_apply]
  constructor
  · exact fun ⟨h,e⟩ => ⟨e 0 (by omega),h,fun j hj => by
      rw [← iterate_succ_apply];exact e (j+1) (by omega)⟩
  · rintro ⟨hy,h,e⟩
    refine ⟨h,?_⟩
    rintro (_|j) hj
    · exact hy
    rw [iterate_succ_apply]
    exact e _ (by omega)
theorem ball_step (n : ℕ) (y : ℤ) : ball (n+1) y ↔ y=1 ∨ ball n (C y) := by
  constructor
  · rintro ⟨_|j,h,e⟩
    · exact Or.inl e
    rw [iterate_succ_apply] at e
    exact .inr ⟨j,by omega,e⟩
  · rintro (rfl|⟨j,h,e⟩)
    · exact ⟨0,by omega,rfl⟩
    exact ⟨j+1,by omega,by rw [iterate_succ_apply,e]⟩
theorem ball_clock (k : ℕ) (y : ℤ) (hk : 1≤k) :
    ball (k + if Even y then 1 else 2) y ↔ ball k (T y) := by
  by_cases he : Even y
  · have hv := Int.even_iff.mp he
    simp [he,ball_step,C,T,hv,show y≠1 by omega]
  · have hv := mt Int.even_iff.mpr he
    have hm : (3*y+1)%2=0 := by omega
    have hn : 3*y+1≠1 := by omega
    simp only [he,ite_false,ball_step,C,hv,hm,hn,ite_true,false_or,T]
    exact or_iff_right_of_imp (by
      intro hy; subst y
      exact ⟨1,hk,by decide⟩)
theorem first_one (y : ℤ) : first 1 y ↔ y=2 := by
  rw [first_step 0,first_zero]
  unfold C; split <;> omega
theorem first_two (y : ℤ) : first 2 y ↔ y=4 := by
  rw [first_step 1,first_one]
  unfold C; split <;> omega
theorem first_even (k : ℕ) (z : ℤ) : first (k+1) (2*z) ↔ first k z := by
  rw [first_step]
  simp [C,show 2*z≠1 by omega]
theorem first_odd (k : ℕ) (z : ℤ) :
    first (k+2) (2*z+1) ↔ z≠0 ∧ first k (3*z+2) := by
  rw [first_step,show C (2*z+1)=2*(3*z+2) by unfold C; split <;> omega,first_even]
  rw [show 2*z+1≠1 ↔ z≠0 by omega]
theorem layer_even (k : ℕ) (z : ℤ) : layer (k+1) 4 (2*z) ↔ layer k 4 z := by
  constructor
  · rintro ⟨_|h,he⟩
    · have := he.2; simp [cost,oddCount] at this
    exact ⟨h,(ce h k 4 z).mp he⟩
  · rintro ⟨h,he⟩; exact ⟨h+1,(ce h k 4 z).mpr he⟩
theorem layer_odd (k : ℕ) (z : ℤ) : layer (k+2) 4 (2*z+1) ↔ layer k 4 (3*z+2) := by
  constructor
  · rintro ⟨_|h,he⟩
    · have := he.2; simp [cost,oddCount] at this
    exact ⟨h,(co h k 4 z).mp he⟩
  · rintro ⟨h,he⟩; exact ⟨h+1,(co h k 4 z).mpr he⟩
theorem first_eq (k : ℕ) (y : ℤ) : first (k+2) y ↔ layer k 4 y := by
  induction k using Nat.twoStepInduction generalizing y with
  | zero => rw [first_two,zero_layer]
  | one =>
    rw [first_step 2,first_two,by_root 0]
    simp only [zero_layer,Nat.zero_ne_add_one,false_and,exists_false,and_false,or_false]
    unfold C; split <;> omega
  | more k ih ih' =>
    obtain ⟨z,rfl|rfl⟩ : ∃ z, y=2*z ∨ y=2*z+1 := ⟨y/2,by omega⟩
    · rw [first_even,layer_even,ih']
    · rw [first_odd,layer_odd,← ih]
      exact and_iff_right_of_imp (by
        intro h hz
        subst z
        exact h.2 1 (by omega) (by decide))
theorem first_fin (n : ℕ) : {y | first n y}.Finite := by
  rcases n with _|_|n
  · simp [first_zero]
  · simp [first_one]
  · simpa only [first_eq] using layer_fin n 4
theorem ball_union (n : ℕ) (y : ℤ) : ball (n+1) y ↔ ball n y ∨ first (n+1) y := by
  constructor
  · rintro ⟨j,h,e⟩
    by_cases he : ball n y
    · exact .inl he
    have hn : ∀ i≤n, C^[i] y≠1 := fun i hi hi' => he ⟨i,hi,hi'⟩
    have ht : j=n+1 := by by_contra hj;exact hn j (by omega) e
    exact .inr ⟨ht ▸ e,fun i hi => hn i (by omega)⟩
  · rintro (⟨j,h,e⟩|⟨e,_⟩)
    · exact ⟨j,by omega,e⟩
    exact ⟨n+1,le_rfl,e⟩
theorem ball_fin (n : ℕ) : {y | ball n y}.Finite := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    exact (ih.union (first_fin (n+1))).subset (fun y h => (ball_union n y).mp h)
def rows (n : ℕ) (S : ℤ → Prop) := ordQ^n * cnt (fun y => first n y ∧ S y)
def balls (n : ℕ) (S : ℤ → Prop) := ordQ^n * cnt (fun y => ball n y ∧ S y)
theorem rows_eq (k : ℕ) (S : ℤ → Prop) : rows (k+2) S = ordQ^2 * mass k 4 S := by
  unfold rows mass
  rw [pow_add,mul_comm (ordQ^k),mul_assoc]
  simp only [first_eq]
theorem ball_lim (S : ℤ → Prop) {v : ℝ} (h : Tendsto (fun n => rows n S) atTop (𝓝 v)) :
    Tendsto (fun n => balls n S) atTop (𝓝 (v/ordP)) := by
  have hp := ordP_pos
  apply contract (r:=ordQ) (by rw [abs_of_pos ordQ_pos]; exact qlt)
  rw [show v/ordP - ordQ*(v/ordP)=v by field_simp;linear_combination -v*ord_add]
  apply (h.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  change rows (n+1) S = balls (n+1) S - ordQ * balls n S
  have he : (fun y => ball (n+1) y ∧ S y) =
      fun y => (ball n y ∧ S y) ∨ (first (n+1) y ∧ S y) := by
    funext y; simp only [ball_union,or_and_right]
  have hd : ∀ y, (ball n y ∧ S y) → (first (n+1) y ∧ S y) → False := by
    rintro y ⟨⟨j,hj,e⟩,_⟩ ⟨hh,_⟩
    exact hh.2 j (by omega) e
  unfold balls rows
  rw [he,cnt_sum ((ball_fin _).subset (fun _ h => h.1))
    ((first_fin _).subset (fun _ h => h.1)) hd,pow_succ]
  ring
theorem odd_rows (n : ℕ) : rows (n+1) (fun y => Odd y) =
    rows (n+1) allZ - ordQ * rows n allZ := by
  have he : cnt (fun y => first (n+1) y ∧ Odd y) = cnt (fun z => first (n+1) (2*z+1)) := by
    symm
    apply cnt_map (fun z => 2*z+1) (by intro a b h; dsimp at h; omega)
    · intro z; exact and_iff_left ⟨z,rfl⟩
    · rintro y ⟨_,z,h⟩; exact ⟨z,h.symm⟩
  simp only [rows,allZ,and_true,he]
  rw [cnt_evenOdd (first_fin (n+1))]
  simp only [first_even,pow_succ]; ring
theorem ordinary_limits [Fact OMA.R_oeis_a391769_R2.H1] : ∃ v : ℝ, 0<v ∧
    Tendsto (fun n => rows n allZ) atTop (𝓝 v) ∧
    Tendsto (fun n => rows n (fun y => Odd y)) atTop (𝓝 (ordP*v)) ∧
    Tendsto (fun n => balls n allZ) atTop (𝓝 (v/ordP)) ∧
    ∀ d a, Tendsto (fun n => balls n (res d a)) atTop (𝓝 ((v/ordP)/3^d)) := by
  obtain ⟨s,hs,h⟩ := root_limit
  let v := ordQ^2*s
  have hq := ordQ_pos
  have f : Tendsto (fun n => rows n allZ) atTop (𝓝 v) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    simpa only [rows_eq,Z] using h.const_mul (ordQ^2)
  refine ⟨v,by unfold v; positivity,f,?_,ball_lim _ f,?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hl := (f.comp (tendsto_add_atTop_nat 1)).sub (f.const_mul ordQ)
    rw [show v-ordQ*v=ordP*v by linear_combination -v*ord_add] at hl
    simpa only [odd_rows,Function.comp_def] using hl
  · intro d a
    rw [show v/ordP/3^d=v/3^d/ordP by ring]
    apply ball_lim
    rw [← tendsto_add_atTop_iff_nat 2]
    simpa only [rows_eq,v,mul_div_assoc] using (class_limit h d a).const_mul (ordQ^2)
end Ordinary
end
-- OEIS
noncomputable section
namespace OMA.S_oeis_a391769
end OMA.S_oeis_a391769
namespace OEIS
open OMA.S_oeis_a391769 Function
end OEIS
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
open OMA.S_oeis_a391769 OEIS
theorem C_nat (x : ℕ) : C x = (step x : ℤ) := by
  simp only [C,step]
  split_ifs <;> omega
theorem iter_nat (n x : ℕ) : C^[n] x = (step^[n] x : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,C_nat,iterate_succ_apply']
theorem ball_nat (n x : ℕ) : ball n x ↔ reachesOne n x := by
  have e : ball n x ↔ ∃ i≤n, step^[i] x=1 := by simp [ball,iter_nat]
  rw [reachesOne,← e]
  exact (and_iff_right_of_imp fun h => by have := ball_pos h; omega).symm
theorem cnt_nat {S : ℤ → Prop} {R : ℕ → Prop} (hp : ∀ y, S y → 0<y)
    (he : ∀ x : ℕ, S x ↔ R x) : cnt S = ({x | R x}.ncard:ℝ) := by
  have e : {y | S y} = (fun x : ℕ => (x:ℤ)) '' {x | R x} := by
    ext y
    constructor
    · intro h
      have h0 := (hp y h).le
      lift y to ℕ using h0
      exact ⟨y,(he y).mp h,rfl⟩
    · rintro ⟨x,h,rfl⟩; exact (he x).mpr h
  rw [cnt,e,Set.ncard_image_of_injective _ Nat.cast_injective]
end Ordinary
namespace OEIS
open Filter
open scoped Topology
end OEIS
end
-- Rays
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
structure Ray where
  j : ℕ
  u : ℤ
namespace Ray
def slope (s : Ray) : ℤ := 3^s.j
def val (s : Ray) (z : ℤ) := s.u + s.slope*z
def bit (s : Ray) (i : ℤ) : ℕ := if Even (s.val i) then 0 else 1
def child (s : Ray) (i : ℤ) : Ray := ⟨s.j+s.bit i,T (s.val i)⟩
def live (s : Ray) (n : ℕ) (z : ℤ) := ball (n-s.j) (s.val z)
def size (s : Ray) (n : ℕ) := ordQ^n * cnt (s.live n)
def joint (s t : Ray) (n : ℕ) := ordQ^n * cnt (fun z => s.live n z ∧ t.live n z)
theorem slopos (s : Ray) : 0<s.slope := by unfold slope; positivity
theorem inj (s : Ray) : Injective s.val := by
  intro a b h
  simp only [val,add_right_inj] at h
  exact mul_left_cancel₀ s.slopos.ne' h
theorem fin (s : Ray) (n : ℕ) : {z | s.live n z}.Finite :=
  (ball_fin (n-s.j)).preimage (f:=s.val) s.inj.injOn
theorem size_eq (s : Ray) (n : ℕ) : size s (n+s.j) = ordQ^s.j * balls n (res s.j s.u) := by
  unfold size balls
  rw [pow_add,mul_comm (ordQ^n),mul_assoc]
  congr 2
  apply cnt_map s.val s.inj
  · intro z
    simp [live,res,val,slope]
  · rintro y ⟨_,z,hz⟩
    exact ⟨z,by unfold val slope;omega⟩
def r := Real.sqrt (ordQ/3)
def w (s : Ray) := r^s.j
theorem rp : 0<r := by have := ordQ_pos; unfold r; positivity
theorem rsq : r^2=ordQ/3 := Real.sq_sqrt (by have := ordQ_pos; positivity)
theorem rlt : r<53/100 := by nlinarith [rsq,ordQ_range.2]
theorem wp (s : Ray) : 0<s.w := pow_pos rp _
theorem qr : ordQ*r^2=ordP := by rw [rsq];rfl
theorem pair_cost : ordQ*(r+r) ≤ 9/10 := by
  nlinarith [rlt,ordQ_range.2,rp]
theorem wstep (s : Ray) (i : ℤ) : (s.child i).w = s.w*r^(s.bit i) := by simp [w,child,pow_add]
def Single (B : ℝ) := ∀ s : Ray, Tendsto s.size atTop (𝓝 (B*s.w^2))
theorem singles [Fact OMA.R_oeis_a391769_R2.H1] : ∃ B : ℝ, 0<B ∧ Single B := by
  obtain ⟨v,hv,_,_,_,hl⟩ := ordinary_limits
  have hp := ordP_pos
  refine ⟨v/ordP,by positivity,fun s => ?_⟩
  rw [← tendsto_add_atTop_iff_nat s.j]
  have ht := (hl s.j s.u).const_mul (ordQ^s.j)
  rw [show ordQ^s.j*(v/ordP/3^s.j)=v/ordP*s.w^2 by
    unfold w;rw [← pow_mul,mul_comm s.j,pow_mul,rsq,div_pow];ring] at ht
  simpa only [size_eq] using ht
theorem pair_nonneg (s t : Ray) (n : ℕ) : 0≤joint s t n :=
  mul_nonneg (pow_nonneg ordQ_pos.le _) (cnt_nonneg _)
theorem pair_le (s t : Ray) (n : ℕ) : joint s t n ≤ s.size n ∧ joint s t n ≤ t.size n := by
  unfold joint size cnt
  constructor
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Set.ncard_le_ncard (fun _ h => h.1) (s.fin n))) (pow_nonneg ordQ_pos.le _)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Set.ncard_le_ncard (fun _ h => h.2) (t.fin n))) (pow_nonneg ordQ_pos.le _)
theorem pair_bound {B : ℝ} (hb : 0<B) (h : Single B) (s t : Ray) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop, joint s t n < B*s.w*t.w + ε := by
  filter_upwards [(h s).eventually (gt_mem_nhds (lt_add_of_pos_right (B*s.w^2) he)),
    (h t).eventually (gt_mem_nhds (lt_add_of_pos_right (B*t.w^2) he))] with n hs ht
  rcases le_total s.w t.w with hst|hst
  · linarith only [hs,(pair_le s t n).1,mul_le_mul_of_nonneg_left hst (mul_pos hb s.wp).le]
  · linarith only [ht,(pair_le s t n).2,mul_le_mul_of_nonneg_left hst (mul_pos hb t.wp).le]
theorem branch (s : Ray) (i z : ℤ) :
    T (s.val (2*z+i)) = (s.child i).val z := by
  have hh : s.val (2*z+i) = s.val i + 2*(s.slope*z) := by unfold val; ring
  rw [hh]
  have ht : Even (s.val i + 2*(s.slope*z)) ↔ Even (s.val i) := by simp [Int.even_iff]
  change T _ = T (s.val i) + (3:ℤ)^(s.j+s.bit i)*z
  unfold bit T
  simp only [ht,pow_add]
  by_cases he : Even (s.val i)
  · simp only [he,ite_true,pow_zero,mul_one]
    unfold slope;omega
  · simp only [he,ite_false,pow_one]
    rw [mul_right_comm ((3:ℤ)^s.j) 3]
    unfold slope;omega
theorem live_step (s : Ray) (n : ℕ) (i z : ℤ) (hn : s.j+2≤n) :
    s.live (n+1) (2*z+i) ↔ (s.child i).live n z := by
  unfold live
  rw [← branch]
  have hh : Even (s.val (2*z+i)) ↔ Even (s.val i) := by
    rw [show s.val (2*z+i)=s.val i +2*(s.slope*z) by unfold val;ring]
    simp [Int.even_iff]
  have he : n+1-s.j = n-(s.child i).j+(if Even (s.val (2*z+i)) then 1 else 2) := by
    simp only [child,bit,hh]
    split <;> omega
  rw [he,ball_clock]
  simp only [child,bit]
  split <;> omega
theorem joint_step (s t : Ray) (n : ℕ) (hs : s.j+2≤n) (ht : t.j+2≤n) :
    joint s t (n+1) = ordQ*(joint (s.child 0) (t.child 0) n + joint (s.child 1) (t.child 1) n) := by
  have h0 (u : Ray) (z : ℤ) (h : u.j+2≤n) :
      u.live (n+1) (2*z) ↔ (u.child 0).live n z := by simpa using live_step u n 0 z h
  unfold joint
  rw [cnt_evenOdd ((s.fin _).subset (fun _ h => h.1))]
  simp only [h0 s _ hs,h0 t _ ht, live_step s n 1 _ hs, live_step t n 1 _ ht,pow_succ]
  ring
theorem bits (s : Ray) :
    (s.bit 0=0 ∧ s.bit 1=1) ∨ (s.bit 0=1 ∧ s.bit 1=0) := by
  have h : Odd s.slope := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
  rw [Int.odd_iff] at h
  simp only [bit,val,mul_zero,mul_one,add_zero,Int.even_iff]
  split_ifs <;> omega
theorem keep (s : Ray) (i : ℤ) :
    2*(s.child i).u = (3:ℤ)^(s.bit i)*s.val i + s.bit i := by
  simp only [child,bit,T,Int.even_iff]
  split <;> norm_num <;> omega
theorem child_diff (s t : Ray) (i z : ℤ) (he : s.bit i=t.bit i) :
    2*((s.child i).val z - (t.child i).val z) =
      (3:ℤ)^(s.bit i)*(s.val (2*z+i)-t.val (2*z+i)) := by
  have hu (u : Ray) : 2*(u.child i).val z =
      (3:ℤ)^(u.bit i)*u.val (2*z+i) + u.bit i := by
    rw [val,mul_add,keep]
    simp only [val,slope,child,pow_add]
    ring
  rw [mul_sub,hu,hu,he]; ring
end Ray
end Ordinary
end
-- Separate
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
namespace Ray
def Separated (s t : Ray) (d : ℕ) : Prop :=
  ∀ z : ℤ, ¬ (2:ℤ)^d ∣ s.val z - t.val z
theorem shrink {s t : Ray} {d : ℕ} {i : ℤ} (he : s.bit i=t.bit i)
    (h : ∀ z : ℤ, ¬ (2:ℤ)^(d+1) ∣ s.val (2*z+i)-t.val (2*z+i)) :
    Separated (s.child i) (t.child i) d := by
  intro z hz
  have hh : (2:ℤ)^(d+1) ∣ (3:ℤ)^(s.bit i)*(s.val (2*z+i)-t.val (2*z+i)) := by
    rw [← child_diff _ _ _ _ he,pow_succ']
    exact mul_dvd_mul_left _ hz
  have hg : IsCoprime ((2:ℤ)^(d+1)) (3^(s.bit i)) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [Int.gcd,Int.natAbs_pow,Int.natAbs_pow]
    exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  exact h z (hg.dvd_of_dvd_mul_left hh)
theorem distinguish {s t : Ray} (h : s≠t) :
    ∃ i : ℤ, (i=0 ∨ i=1) ∧ s.val i≠t.val i := by
  by_contra! hn
  have h0 := hn 0 (.inl rfl)
  have h1 := hn 1 (.inr rfl)
  simp only [val,mul_one,mul_zero,add_zero,slope] at h0 h1
  have hj : s.j=t.j := (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective (by omega)
  exact h (by cases s; cases t; congr)
theorem nonzero_pow {x : ℤ} (h : x≠0) :
    ¬ (2:ℤ)^(x.natAbs+1) ∣ x := by
  intro hd
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow] at ht
  change (2:ℕ)^(x.natAbs+1) ≤ x.natAbs at ht
  exact (Nat.lt_two_pow_self (n:=x.natAbs+1)).not_ge (by omega)
theorem escaping_child {s t : Ray} (hne : s≠t)
    (he : ∀ i : ℤ, i=0 ∨ i=1 → s.bit i=t.bit i) :
    ∃ d, Separated (s.child 0) (t.child 0) d ∨ Separated (s.child 1) (t.child 1) d := by
  let F (d : ℕ) := ∃ i : ℤ, (i=0 ∨ i=1) ∧ ¬(2:ℤ)^(d+1) ∣ s.val i-t.val i
  have hf : ∃ d, F d := by
    obtain ⟨i,hi,hu⟩ := distinguish hne
    exact ⟨_,i,hi,nonzero_pow (sub_ne_zero.mpr hu)⟩
  let d := Nat.find hf
  have hd (i : ℤ) (hi : i=0 ∨ i=1) : (2:ℤ)^d ∣ s.val i-t.val i := by
    by_cases hz : d=0
    · simp [hz]
    have hs : ¬F (d-1) := Nat.find_min hf (by change d-1 < d;omega)
    by_contra h
    exact hs ⟨i,hi,by rwa [Nat.sub_add_cancel (by omega : 1≤d)]⟩
  have hm : (2:ℤ)^d ∣ s.slope-t.slope := by
    have hh := dvd_sub (hd 1 (.inr rfl)) (hd 0 (.inl rfl))
    simp only [val,mul_one,mul_zero,add_zero] at hh
    rw [show s.slope-t.slope=(s.u+s.slope-(t.u+t.slope))-(s.u-t.u) by ring]
    exact hh
  obtain ⟨i,hi,hu⟩ := (show F d from Nat.find_spec hf)
  have hc : Separated (s.child i) (t.child i) d := by
    apply shrink (he i hi)
    intro z hz
    apply hu
    have h2 : (2:ℤ)^(d+1) ∣ 2*(s.slope-t.slope)*z := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hm) _
    convert dvd_sub hz h2 using 1 <;> try rfl
    unfold val;ring
  refine ⟨d,?_⟩
  rcases hi with rfl|rfl
  · exact Or.inl hc
  · exact Or.inr hc
end Ray
end Ordinary
end
-- Oscillation
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
namespace Ray
def Osc (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ m≥N, ∀ n≥N, |u m-u n| ≤ L+ε
theorem Osc.mono {u : ℕ → ℝ} {a b : ℝ} (h : Osc u a) (hab : a≤b) : Osc u b := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  exact ⟨N,fun m hm n hn => (hN m hm n hn).trans (by linarith)⟩
theorem osc_of_limit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    Osc u 0 := by
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε he
  exact ⟨N,fun m hm n hn => by simpa [Real.dist_eq] using (hN m hm n hn).le⟩
theorem initial {B : ℝ} (hb : 0<B) (h : Single B) (s t : Ray) :
    Osc (joint s t) (B*s.w*t.w) := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (pair_bound hb h s t ε he)
  refine ⟨N,fun m hm n hn => ?_⟩
  apply abs_le.mpr
  constructor <;> linarith only [hN m hm,hN n hn,pair_nonneg s t m,pair_nonneg s t n]
theorem combine (s t : Ray) {a b : ℝ}
    (h0 : Osc (joint (s.child 0) (t.child 0)) a)
    (h1 : Osc (joint (s.child 1) (t.child 1)) b) :
    Osc (joint s t) (ordQ*(a+b)) := by
  intro ε he
  obtain ⟨M,hM⟩ := h0 (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := h1 (ε/2) (by positivity)
  refine ⟨M+N+s.j+t.j+3,?_⟩
  rintro (_|m) hm (_|n) hn <;> try omega
  rw [joint_step _ _ m (by omega) (by omega),joint_step _ _ n (by omega) (by omega),
      ← mul_sub,add_sub_add_comm,abs_mul,abs_of_pos ordQ_pos]
  have h := add_le_add (hM m (by omega) n (by omega)) (hN m (by omega) n (by omega))
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans h) ordQ_pos.le).trans ?_
  linarith only [mul_lt_mul_of_pos_right qlt he]
def Good (L : ℝ) := ∀ s t : Ray, Osc (joint s t) (L*s.w*t.w)
theorem merge (s t : Ray) {L A B C : ℝ} (hl : 0≤L)
    (h0 : Osc (joint (s.child 0) (t.child 0)) (A*L*(s.child 0).w*(t.child 0).w))
    (h1 : Osc (joint (s.child 1) (t.child 1)) (B*L*(s.child 1).w*(t.child 1).w))
    (he : ordQ*(A*r^(s.bit 0)*r^(t.bit 0)+B*r^(s.bit 1)*r^(t.bit 1)) ≤ C) :
    Osc (joint s t) (C*L*s.w*t.w) := by
  apply (combine s t h0 h1).mono
  simp only [wstep]
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg (mul_nonneg hl s.wp.le) t.wp.le)]
theorem flip {L : ℝ} (hl : 0≤L) (h : Good L) (s t : Ray)
    (hne : s.bit 0 ≠ t.bit 0) :
    Osc (joint s t) (9/10*L*s.w*t.w) := by
  apply merge s t (A:=1) (B:=1) hl
  · simpa using h (s.child 0) (t.child 0)
  · simpa using h (s.child 1) (t.child 1)
  rcases bits s with ⟨a,b⟩|⟨a,b⟩ <;> rcases bits t with ⟨c,d⟩|⟨c,d⟩ <;>
    first | omega | simpa [a,b,c,d] using pair_cost
theorem same_bits {s t : Ray} (he : s.bit 0=t.bit 0) :
    ∀ i : ℤ, i=0 ∨ i=1 → s.bit i = t.bit i := by
  rintro i (rfl|rfl)
  · exact he
  rcases bits s with ⟨a,b⟩|⟨a,b⟩ <;> rcases bits t with ⟨c,d⟩|⟨c,d⟩ <;> omega
theorem budget (x y z : ℝ) (s t : Ray) (he : s.bit 0=t.bit 0)
    (h0 : ordQ*x+ordP*y≤z) (h1 : ordP*x+ordQ*y≤z) :
    ordQ*(x*r^(s.bit 0)*r^(t.bit 0)+y*r^(s.bit 1)*r^(t.bit 1)) ≤ z := by
  rw [← he,← same_bits he 1 (.inr rfl)]
  rcases bits s with ⟨a,b⟩|⟨a,b⟩
  · simp only [a,b,pow_zero,pow_one,mul_one]
    linarith only [h0,congrArg (fun u => y*u) qr]
  · simp only [a,b,pow_zero,pow_one,mul_one]
    linarith only [h1,congrArg (fun u => x*u) qr]
theorem forced {L : ℝ} (hl : 0≤L) (h : Good L) (d : ℕ) (s t : Ray)
    (hd : Separated s t d) :
    Osc (joint s t) (9/10*L*s.w*t.w) := by
  induction d generalizing s t with
  | zero => exact False.elim (hd 0 (by simp))
  | succ d ih =>
    by_cases he : s.bit 0=t.bit 0
    · apply merge s t (A:=9/10) (B:=9/10) hl
      · exact ih _ _ (shrink he fun z => hd _)
      · exact ih _ _ (shrink (same_bits he 1 (.inr rfl)) fun z => hd _)
      apply budget _ _ _ s t he <;> linarith [ord_add]
    exact flip hl h s t he
theorem improve {B L : ℝ} (hb : Single B) (hl : 0≤L) (h : Good L) :
    Good (99/100*L) := by
  intro s t
  by_cases eq : s=t
  · subst t
    have ht : joint s s = s.size := by funext n; simp [joint,size]
    rw [ht]
    exact (osc_of_limit (hb s)).mono (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hl) s.wp.le) s.wp.le)
  by_cases he : s.bit 0=t.bit 0
  · obtain ⟨d,hd|hd⟩ := escaping_child eq (same_bits he)
    · apply merge s t (A:=9/10) (B:=1) hl (forced hl h d _ _ hd)
      · simpa using h (s.child 1) (t.child 1)
      apply budget _ _ _ s t he <;> linarith [ord_add,ordQ_range.1,ordQ_range.2]
    · refine merge s t (A:=1) (B:=9/10) hl ?_ (forced hl h d _ _ hd) ?_
      · simpa using h (s.child 0) (t.child 0)
      apply budget _ _ _ s t he <;> linarith [ord_add,ordQ_range.1,ordQ_range.2]
  exact (flip hl h s t he).mono (by
    linarith only [mul_nonneg (mul_nonneg hl s.wp.le) t.wp.le])
theorem joint_limit [Fact OMA.R_oeis_a391769_R2.H1] (s t : Ray) : ∃ a : ℝ, Tendsto (joint s t) atTop (𝓝 a) := by
  obtain ⟨B,hB,h⟩ := singles
  have hg (i : ℕ) : Good ((99/100:ℝ)^i*B) := by
    induction i with
    | zero => rw [pow_zero,one_mul];exact initial hB h
    | succ i ih => rw [pow_succ',mul_assoc];exact improve h (by positivity) ih
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤99/100)
    (by norm_num)).mul_const B).mul_const s.w).mul_const t.w
  simp only [zero_mul] at ht
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨N,hN⟩ := hg i s t (ε/2) (half_pos he)
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  linarith [hN m hm n hn]
end Ray
end Ordinary
end
-- Gap
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical
open OMA.S_oeis_a391769
theorem top_mem (n : ℕ) : ball n (2^n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    rw [pow_succ',ball_step]
    exact .inr (by simpa [C] using ih)
theorem top_le (n : ℕ) (x : ℤ) (h : ball n x) : x ≤ 2^n := by
  induction n generalizing x with
  | zero => simp [ball] at h; simp [h]
  | succ n ih =>
    rw [pow_succ']
    rcases (ball_step n x).mp h with h1|h1
    · have := ball_pos (top_mem n)
      omega
    have hu := ih _ h1
    unfold C at hu
    have := ball_pos (top_mem n)
    split at hu <;> omega
def gap (n : ℕ) (x : ℤ) := ball n x ∧ ¬ball n (x+1) ∧ x < 2^n
theorem gap_cnt (n : ℕ) : cnt (gap n) = (gapCount n:ℝ) := by
  unfold gapCount
  apply cnt_nat (fun _ h => ball_pos h.1)
  intro x
  have e : (x:ℤ) < 2^n ↔ ∃ y : ℕ, x<y ∧ reachesOne n y := by
    constructor
    · intro hx
      refine ⟨2^n,by exact_mod_cast hx,(ball_nat _ _).mp ?_⟩
      simpa using top_mem n
    · rintro ⟨y,hy,hb⟩
      exact lt_of_lt_of_le (by exact_mod_cast hy : (x:ℤ)<y)
        (top_le _ _ ((ball_nat _ _).mpr hb))
  simp only [gap,ball_nat,← Nat.cast_one (R:=ℤ),← Nat.cast_add,e]
def adj (n : ℕ) (y : ℤ) := ball n y ∧ ball n (y+1)
theorem split_ball (n : ℕ) :
    cnt (ball n) = cnt (adj n) + (gapCount n:ℝ) + 1 := by
  let top : ℤ → Prop := fun y => y=2^n
  have ht : {y | top y}.Finite := Set.finite_singleton _
  have ht' : cnt top = 1 := by simp [cnt,top]
  have he : ball n = fun y => (adj n y ∨ gap n y) ∨ top y := by
    funext y; apply propext
    constructor
    · intro h
      have hu := top_le n y h
      rcases hu.eq_or_lt with h'|h'
      · exact .inr h'
      by_cases hc : ball n (y+1)
      · exact .inl (.inl ⟨h,hc⟩)
      exact .inl (.inr ⟨h,hc,h'⟩)
    · rintro ((h|h)|h)
      · exact h.1
      · exact h.1
      · change y=2^n at h; rw [h]; exact top_mem n
  have ha : {y | adj n y}.Finite := (ball_fin _).subset fun _ h => h.1
  have hg : {y | gap n y}.Finite := (ball_fin _).subset fun _ h => h.1
  have hd : ∀ y, (adj n y ∨ gap n y) → top y → False := by
    intro y h ht
    change y=2^n at ht
    rcases h with h|h
    · have := top_le _ _ h.2; omega
    · exact h.2.2.ne ht
  have hu : {y | adj n y ∨ gap n y}.Finite := ha.union hg
  rw [he,cnt_sum hu ht hd,cnt_sum ha hg (fun _ a g => g.2.1 a.2),ht',gap_cnt]
def leftRay : Ray := ⟨0,0⟩
def rightRay : Ray := ⟨0,1⟩
theorem left_eq (n : ℕ) : leftRay.size n = ordQ^n * cnt (ball n) := by
  unfold Ray.size
  congr 1
  apply cnt_congr
  intro y
  simp [Ray.live,leftRay,Ray.val,Ray.slope]
theorem adj_eq (n : ℕ) : Ray.joint leftRay rightRay n = ordQ^n * cnt (adj n) := by
  unfold Ray.joint
  congr 1
  apply cnt_congr
  intro y
  simp [Ray.live,leftRay,rightRay,Ray.val,Ray.slope,adj,add_comm (1:ℤ)]
theorem adj_bound {B a : ℝ} (h : Ray.Single B)
    (ha : Tendsto (Ray.joint leftRay rightRay) atTop (𝓝 a)) : a ≤ 2*ordP*B := by
  have ht := ((h (rightRay.child 0)).add (h (leftRay.child 1))).const_mul ordQ
  have hz : a ≤ ordQ * (B*(rightRay.child 0).w^2 + B*(leftRay.child 1).w^2) := by
    apply le_of_tendsto_of_tendsto (ha.comp (tendsto_add_atTop_nat 1)) ht
    filter_upwards [eventually_ge_atTop 2] with n hn
    change Ray.joint leftRay rightRay (n+1) ≤ _
    rw [Ray.joint_step _ _ n hn hn]
    exact mul_le_mul_of_nonneg_left (add_le_add (Ray.pair_le _ _ _).2
      (Ray.pair_le _ _ _).1) ordQ_pos.le
  have h1 : (rightRay.child 0).w=Ray.r := by
    change Ray.r^(0+(if Even (1:ℤ) then 0 else 1 : ℕ))=_
    norm_num
  have h2 : (leftRay.child 1).w=Ray.r := by
    change Ray.r^(0+(if Even (1:ℤ) then 0 else 1 : ℕ))=_
    norm_num
  rw [h1,h2] at hz
  linarith only [hz,congrArg (fun u => 2*B*u) Ray.qr]
theorem gap_limit [Fact OMA.R_oeis_a391769_R2.H1] : ∃ g : ℝ, 0<g ∧
    Tendsto (fun n => ordQ^n * (gapCount n:ℝ)) atTop (𝓝 g) := by
  obtain ⟨B,hB,h⟩ := Ray.singles
  obtain ⟨a,ha⟩ := Ray.joint_limit leftRay rightRay
  have hab := adj_bound h ha
  have hpos : 0<B-a := by nlinarith [ordP_le]
  have ht := h leftRay
  rw [show leftRay.w=1 by simp [Ray.w,leftRay],one_pow,mul_one] at ht
  have hh := (ht.sub ha).sub (tendsto_pow_atTop_nhds_zero_of_lt_one ordQ_pos.le qlt)
  rw [sub_zero] at hh
  refine ⟨B-a,hpos,hh.congr' ?_⟩
  filter_upwards with n
  rw [left_eq,adj_eq,split_ball]
  ring
end Ordinary
namespace OMA.S_oeis_a391769
end OMA.S_oeis_a391769
end
theorem OMA.solution : OMA.R_oeis_a391769_R2.H2 := by
  intro hbins
  have seed : Fact OMA.R_oeis_a391769_R2.H1 := ⟨hbins⟩
  exact Ordinary.gap_limit
