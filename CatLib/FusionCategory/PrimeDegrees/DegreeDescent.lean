/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:00:09 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Conjugacy
public import CatLib.FusionCategory.PrimeDegrees.IntegralSupport
public import CatLib.FusionCategory.PrimeDegrees.SquareDivisors
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.GroupTheory.ConjugacyPrimes

/-! # Prime support of integral simple degrees under gauging -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees.Supported
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k C D G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
  [Category* D] [FusionCategory k D] {m : ℕ} (s : Supported k C m)

include s in
theorem obj (X : C) [Simple X] {n : ℕ} (d : fusionFPDim k X = n) : n ∣ m :=
  s (SimpleClass.of X) n ((fusionFPDim_iso k (SimpleClass.repOfIso X)).trans d)

include s in
theorem of_embedding (F : D ⥤ C) [F.Additive] [F.Linear k] [F.Monoidal]
    (ff : F.FullyFaithful) : Supported k D m := by
  intro i n d
  let := FusionImage.simple k F ff i.rep
  exact s.obj (F.obj i.rep) ((fusionFPDim_map k F
    (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm _).trans d)

variable [Group G] [Fintype G] [CategoricalGroupAction G D] [TensorGroupAction k G D]
  [Fintype (SimpleClass D)] [CharZero k]
  (e : C ≌ EquivariantObject G D) [e.functor.Monoidal] [e.functor.Additive]

omit [Fintype (SimpleClass D)] in
include s e in
theorem upstairs (Y : EquivariantObject G D) [Simple Y] {n : ℕ}
    (d : fusionFPDim k Y = n) : n ∣ m := by
  let := simple_obj e.inverse Y
  apply s.obj (e.inverse.obj Y)
  rw [← fusionFPDim_map k e.functor (fun V W => (Functor.Monoidal.μIso _ V W).symm)
    (Functor.Monoidal.εIso _).symm]
  exact (fusionFPDim_iso k (e.counitIso.app Y)).trans d

include s e in
theorem descent : Supported k D m := by
  intro i n d
  obtain ⟨Y,simple,a,eq⟩ := simple_multiple (k := k) G i.rep
  apply (dvd_mul_left n a).trans
  exact s.upstairs e Y (by rw [eq,d,Nat.cast_mul])

variable [e.functor.Linear k]

include s e in
/-- Every class size on the derived group divides the same bound as
the integral simple dimensions upstairs. -/
theorem class_dvd (w : IsWeaklyIntegralFusion (C := C) k)
    {γ : FusionGrading k D G} (b : CrossedBraiding γ) (hf : γ.IsFaithful) :
    ∀ x ∈ commutator G, (Subgroup.centralizer {x}).index ∣ m := by
  have wd : IsWeaklyIntegralFusion (C := D) k := by
    apply (weaklyIntegral_iff_of_rational_index k (C := D) (D := C)
      (r := Fintype.card G) (by positivity) ?_).mp w
    rw [fusionGlobalFPDim_equivalence k e,EquivariantObject.globalFPDim,Rat.cast_natCast]
  intro x hx
  obtain ⟨i,deg,z,d⟩ := γ.commutator_le_integralSupport hf wd hx
  have pos : 0 ≤ z := by
    have t := fusionFPDim_rep_pos k i
    rw [d] at t
    exact_mod_cast t.le
  obtain ⟨Y,simple,n,eq⟩ := b.class_multiple ((γ.component_simple_rep _ i).mpr deg)
  apply dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ n) z.toNat)
  exact s.upstairs e Y (by rw [eq,d,Nat.cast_mul _ z.toNat,← Int.cast_natCast z.toNat,Int.toNat_of_nonneg pos])

include e in
theorem solvable {p q a c : ℕ} (sup : Supported k C (p^a*q^c)) (hp : p.Prime)
    (hq : q.Prime) (w : IsWeaklyIntegralFusion (C := C) k)
    {γ : FusionGrading k D G} (b : CrossedBraiding γ) (hf : γ.IsFaithful) :
    Group.IsSolvable G :=
  ConjugacyPrimes.solvable hp hq (sup.class_dvd e w b hf)

end CatLib.PrimeDegrees.Supported
