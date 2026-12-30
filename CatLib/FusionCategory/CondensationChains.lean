/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:37:00 +08:00
-/
module

public import CatLib.Combinatorics.SeriesLifting
public import CatLib.FusionCategory.CondensableIndex

/-! # Strict chains of connected étale extensions

The product of the successive indices depends only on the endpoints.
The bound by powers of two holds for any chain, and equality detects
chains whose successive indices are all two. Every initial algebra admits
a longest chain, terminating in a maximal algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory
open scoped ENat
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

variable (p : LTSeries (CondensableAlgebraClass k C))

/-- Equality is attained exactly by successive extensions of index two. -/
theorem fpIndex_eq_pow_length_iff :
    p.head.fpIndex p.last = 2 ^ p.length ↔
      ∀ i : Fin p.length, (p i.castSucc).fpIndex (p i.succ) = 2 := by
  change (p 0).fpIndex (p (Fin.last p.length)) = _ ↔ _
  rw [← prod_fpIndex]
  constructor
  · intro h i
    by_contra ne
    have lt := Finset.prod_lt_prod₀ (s := Finset.univ)
      (fun _ _ => (zero_lt_two : (0 : ℝ) < 2)) (fun j _ => two_le_fpIndex (p.step j))
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (two_le_fpIndex (p.step i)) (Ne.symm ne)⟩
    simp [h] at lt
  · intro h
    simp [h]

/-- Every connected étale algebra begins a chain of greatest possible length.
At every intermediate algebra the remaining length is again optimal. -/
theorem exists_longest_series (x : CondensableAlgebraClass k C) :
    ∃ q : LTSeries (CondensableAlgebraClass k C), q.head = x ∧
      q.length = Order.coheight x ∧ IsMax q.last ∧
      ∀ i : Fin (q.length+1), Order.coheight (q i) = i.rev := by
  let := finiteDimensionalOrder (k := k) (C := C)
  obtain ⟨q,head,len⟩ := Order.exists_series_of_coheight_eq_coe x
    (ENat.natCast_toNat (Order.coheight_lt_top x).ne).symm
  have e : (q.length : ℕ∞) = Order.coheight x := by
    rw [len, ENat.natCast_toNat (Order.coheight_lt_top x).ne]
  have optimal := Order.coheight_eq_index_of_length_eq_head_coheight
    (p := q) (by rw [head,e])
  refine ⟨q, head, e, Order.coheight_eq_zero.mp ?_, optimal⟩
  simpa using! optimal (Fin.last q.length)

/-- A dimension bound on how much further one can condense after a
specified connected étale algebra. -/
theorem coheight_bound (x : CondensableAlgebraClass k C) :
    2 ^ (Order.coheight x).toNat * x.fpDim ≤ fusionGlobalFPDim (C := C) k := by
  obtain ⟨q,rfl,len,_,_⟩ := exists_longest_series x
  rw [← len,ENat.toNat_natCast]
  exact ((le_div_iff₀ q.head.fpDim_pos).mp (pow_length_le_fpIndex q)).trans
    q.last.fpDim_le_global

/-- A proper extension of index less than four has no proper intermediate
connected étale algebra. -/
theorem covBy_of_fpIndex_lt_four {x y : CondensableAlgebraClass k C}
    (h : x < y) (small : x.fpIndex y < 4) : x ⋖ y := by
  refine ⟨h, fun z hx hy => small.not_ge ?_⟩
  rw [← fpIndex_mul x z y]
  exact (show (4 : ℝ) = 2 * 2 by norm_num).le.trans
    (mul_le_mul (two_le_fpIndex hx) (two_le_fpIndex hy) zero_le_two
      (zero_le_two.trans (two_le_fpIndex hx)))

/-- The initial algebra is already maximal exactly in a completely
anisotropic category. -/
theorem isMax_bot_iff_anisotropic :
    IsMax (⊥ : CondensableAlgebraClass k C) ↔ IsCompletelyAnisotropic k C := by
  rw [completelyAnisotropic_iff_subsingleton, ← Order.krullDim_eq_zero_iff_of_orderBot,
    ← Order.coheight_bot_eq_krullDim, ← Order.coheight_eq_zero]
  exact WithBot.coe_eq_coe.symm

section Transport
variable {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]

/-- A common rescaling of algebra dimensions preserves all relative indices. -/
theorem fpIndex_of_scale (F : CondensableAlgebraClass k D → CondensableAlgebraClass k C)
    {d : ℝ} (scale : ∀ x, (F x).fpDim = d * x.fpDim)
    (x y : CondensableAlgebraClass k D) : (F x).fpIndex (F y) = x.fpIndex y := by
  have pos : 0 < d := by simpa only [scale, fpDim_bot, mul_one] using (F ⊥).fpDim_pos
  rw [fpIndex, fpIndex, scale, scale, mul_div_mul_left _ _ pos.ne']

/-- A monotone map preserving relative indices preserves strict steps. -/
theorem strictMono_of_fpIndex (F : CondensableAlgebraClass k D →o CondensableAlgebraClass k C)
    (ind : ∀ x y, (F x).fpIndex (F y) = x.fpIndex y) : StrictMono F := by
  intro x y h
  refine lt_of_le_of_ne (F.monotone h.le) fun he => h.ne ((fpIndex_eq_one_iff h.le).mp ?_)
  rw [← ind, he, fpIndex_self]

end Transport

/-- Relative indices in their order along a strict chain. -/
def fpIndices : List ℝ :=
  List.ofFn fun i : Fin p.length => (p i.castSucc).fpIndex (p i.succ)

omit [IsAlgClosed k] in
@[simp] theorem length_fpIndices : (fpIndices p).length = p.length := List.length_ofFn

@[simp] theorem prod_fpIndices : (fpIndices p).prod = p.head.fpIndex p.last := by
  rw [fpIndices, List.prod_ofFn]
  exact prod_fpIndex p

/-- Strict chains from the specified starting class to a maximal algebra,
with a prescribed list of successive indices. A chain may skip intermediate
classes. -/
def terminalSeries (x : CondensableAlgebraClass k C) (indices : List ℝ) :=
  {q : LTSeries (CondensableAlgebraClass k C) //
    q.head = x ∧ IsMax q.last ∧ fpIndices q = indices}

section Transport
variable {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    (F : CondensableAlgebraClass k C → CondensableAlgebraClass k D)
    (hf : StrictMono F) (ind : ∀ x y, (F x).fpIndex (F y) = x.fpIndex y)

include ind hf

omit [IsAlgClosed k] in
/-- An index preserving map preserves the ordered list, including every
intermediate index. -/
theorem fpIndices_map : fpIndices (p.map F hf) = fpIndices p := by
  refine congrArg List.ofFn ?_
  exact funext fun i => ind _ _

/-- Surjectivity on each upper interval gives precisely the same possible
index sequences terminating at maximal algebras, even when several
different base embeddings have identical images. -/
theorem terminalSeries_nonempty_iff
    (image : ∀ x, F '' Set.Ici x = Set.Ici (F x))
    (x : CondensableAlgebraClass k C) (indices : List ℝ) :
    Nonempty (terminalSeries (F x) indices) ↔ Nonempty (terminalSeries x indices) := by
  have max_iff (y : CondensableAlgebraClass k C) : IsMax (F y) ↔ IsMax y := by
    rw [← Order.coheight_eq_zero, hf.coheight_of_image_Ici image, Order.coheight_eq_zero]
  constructor
  · rintro ⟨⟨s, head, last, eq⟩⟩
    obtain ⟨q, start, rfl⟩ := hf.lift_series_of_image_Ici image x s head
    exact ⟨q, start, (max_iff _).mp last, (fpIndices_map q F hf ind).symm.trans eq⟩
  · rintro ⟨⟨q, rfl, last, eq⟩⟩
    exact ⟨q.map F hf, rfl, (max_iff _).mpr last, (fpIndices_map q F hf ind).trans eq⟩

end Transport

end CatLib.CondensableAlgebraClass
