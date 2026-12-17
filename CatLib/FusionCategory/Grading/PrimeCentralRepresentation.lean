/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:04:30 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralUnitExtension
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.Models.FiniteGroupRepresentations.GroupAlgebra
public import CatLib.HopfAlgebra.FiniteModuleRep.Equivalence
public import CatLib.CategoryTheory.FGModuleSimple
public import Mathlib.RepresentationTheory.Irreducible

/-! # The prime-order case of EGNO Proposition 9.13.1

A nontrivial line in the central representation category lies above the
unit. Its half-braiding on each simple object gives the degree.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical MonoidAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- A simple object supported on copies of the tensor unit is the unit. -/
theorem unit_iso_of_simple_sum {C : Type*} [Category* C] [FusionCategory k C]
    (Y : C) [Simple Y] (h : IsSumOfTensorUnits Y) : Nonempty (Y ≅ 𝟙_ C) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let y := SimpleClass.of Y
  let e := SimpleClass.repOfIso Y
  have hy : y = fusionUnitClass k := ((simpleSupport_unit_iff k Y).mpr h) y
    ⟨e.hom, fun z => id_nonzero Y (by simpa [z] using e.inv_hom_id.symm)⟩
  exact SimpleClass.of_eq_iff.mp hy

/-- If the invertible classes in the source of a central embedding have
prime order, their half-braidings yield a faithful prime cyclic grading. -/
theorem exists_prime_grading_of_central_embedding {C S : Type*} [Category* C] [Category* S]
    [FusionCategory k C] [Fintype (SimpleClass C)] [MonoidalCategory S]
    (F : S ⥤ Center C) [F.Monoidal] (ff : F.FullyFaithful)
    (sums : ∀ X, IsSumOfTensorUnits (F.obj X).1) {p : ℕ} (hp : p.Prime)
    (card : Nat.card (Skeleton S)ˣ = p) :
    ∃ γ : FusionGrading k C (Multiplicative (ZMod p)), γ.IsFaithful := by
  let : Finite (Skeleton S)ˣ := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let : Nontrivial (Skeleton S)ˣ := Finite.one_lt_card_iff_nontrivial.mp (card ▸ hp.one_lt)
  obtain ⟨u, nu⟩ := exists_ne (1 : (Skeleton S)ˣ)
  let W := (fromSkeleton S).obj u.val
  have cls : toSkeleton W = u.val := toSkeleton_fromSkeleton_obj _
  have w : IsTensorInvertible W := (isTensorInvertible_iff_isUnit _).mpr (cls ▸ u.isUnit)
  let Z := F.obj W
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple Z.1 := (w.map (F ⋙ Center.forget C)).simple
  obtain ⟨e⟩ := unit_iso_of_simple_sum k Z.1 (sums W)
  apply TensorIdentityAut.exists_prime_grading_of_unit_lift k Z e _ hp
  · change (Skeleton.monoidHom F u.val) ^ p = 1
    have power : u ^ p = 1 := card ▸ pow_card_eq_one'
    rw [← map_pow, ← Units.val_pow_eq_pow_val, power, Units.val_one, map_one]
  · rintro ⟨i⟩
    apply nu
    apply Units.ext
    rw [← cls]
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨ff.preimageIso (i ≪≫ Functor.Monoidal.εIso F)⟩

namespace FiniteGroupRepresentations
universe u
variable {K G : Type u} [Field K] [IsAlgClosed K] [Group G] [Finite G]
    [NeZero (Nat.card G : K)]

/-- All simple representations of an abelian group in the split semisimple
case have dimension one and are tensor-invertible. -/
theorem pointed_of_commutative [IsMulCommutative G] :
    IsPointedTensorCategory (C := FDRep K G) := by
  let := Fintype.ofFinite (SimpleClass (FDRep K G))
  intro X sx
  let i := SimpleClass.of X
  let F := groupAlgebraFunctor K G ⋙ (FiniteModuleRep.fgEquivalence K K[G]).functor
  let : Representation.IsIrreducible (i.rep.ρ : Representation K G i.rep) :=
    (Representation.irreducible_iff_isSimpleModule_asModule (i.rep.ρ : Representation K G i.rep)).mpr
      ((FGModuleCat.simple_iff_isSimpleModule (F.obj i.rep)).mp (simple_obj F i.rep))
  have one := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative
    (i.rep.ρ : Representation K G i.rep)
  exact (tensorInvertible_of_fusionFPDim_sq K i
    (by rw [fusionFPDim_eq_finrank, one]; norm_num)).of_iso (SimpleClass.repOfIso X)

/-- Proposition 9.13.1 for any finite group of prime order. The resulting
grading is indexed by the original group, over any algebraically closed
field in which its order is invertible. -/
theorem exists_grading_of_prime_central_rep {C : Type*} [Category* C] [FusionCategory K C]
    [Fintype (SimpleClass C)] (F : FDRep K G ⥤ Center C) [F.Monoidal]
    (ff : F.FullyFaithful) (sums : ∀ X, IsSumOfTensorUnits (F.obj X).1)
    (prime : (Nat.card G).Prime) : ∃ γ : FusionGrading K C G, γ.IsFaithful := by
  let : Fact (Nat.card G).Prime := ⟨prime⟩
  let cyc : IsCyclic G := isCyclic_of_prime_card rfl
  let : IsMulCommutative G := ⟨⟨cyc.commGroup.mul_comm⟩⟩
  let := Fintype.ofFinite (SimpleClass (FDRep K G))
  have pt := pointed_of_commutative (K := K) (G := G)
  let : Simple (𝟙_ (FDRep K G)) := FusionCategory.simpleUnit K
  have card : Nat.card (Skeleton (FDRep K G))ˣ = Nat.card G := by
    rw [← Nat.card_congr (simpleClassEquivTensorUnits pt), Nat.card_eq_fintype_card]
    exact_mod_cast ((pointed_iff_globalFPDim_eq_rank K).mp pt).symm.trans (globalFPDim K G)
  obtain ⟨γ, faithful⟩ := exists_prime_grading_of_central_embedding K F ff sums prime card
  let e := zmodCyclicMulEquiv cyc
  let δ : FusionGrading K C G := {
    degree := fun i => e (γ.degree i)
    mul_degree := fun i j l h => by rw [γ.mul_degree i j l h, map_mul] }
  exact ⟨δ, e.surjective.comp faithful⟩

end FiniteGroupRepresentations
end CatLib
