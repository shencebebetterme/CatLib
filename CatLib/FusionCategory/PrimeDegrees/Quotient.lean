/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:54:09 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Powers
public import CatLib.FusionCategory.Grading.HallDeequivariantization

/-! # Prime-power dimensions descend through the transparent stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C] {p : ℕ}

open Deequivariantization GaloisAlgebra FiniteGroupRepresentations BraidedCategory

theorem Powers.descent {D : Type (u+1)} [CategoryTheory.Category.{u} D]
    [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    (s : Powers k C p) (hp : p.Prime) (int : IsIntegralFusion (C := D) k)
    (e : C ≌ EquivariantObject G D) [e.functor.Monoidal] [e.functor.Additive] :
    Powers k D p := by
  intro i
  obtain ⟨m,_,d⟩ := int.exists_pos_nat i
  obtain ⟨Y,simple,n,eq⟩ := simple_multiple (k := k) G i.rep
  let := simple_obj e.inverse Y
  obtain ⟨a,h⟩ := s.simple (e.inverse.obj Y)
  rw [← fusionFPDim_map k e.functor (fun V W => (Functor.Monoidal.μIso _ V W).symm)
    (Functor.Monoidal.εIso _).symm, show fusionFPDim k (e.functor.obj (e.inverse.obj Y)) = fusionFPDim k Y from
      fusionFPDim_iso k (e.counitIso.app Y),eq,d] at h
  have t : n*m = p^a := by exact_mod_cast h
  obtain ⟨b,_,e'⟩ := (Nat.dvd_prime_pow hp).mp (show m ∣ p^a by rw [← t]; exact dvd_mul_left ..)
  exact ⟨b,by rw [d,e']⟩

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

theorem Powers.quotient (s : Powers k C p) (hp : p.Prime) (int : IsIntegralFusion (C := C) k)
    (j : LinearBraidedEmbedding k (FDRep k G) C) (gt : 1 < Nat.card G)
    [Group.IsSolvable G] (tr : image j ≤ (⊤ : ClosedSimpleClasses k C).centralizer) :
    ∃ (D : Type (u+1)) (_ : CategoryTheory.Category.{u} D) (_ : BraidedFusionCategory k D),
      IsIntegralFusion (C := D) k ∧ Powers k D p ∧
      fusionGlobalFPDim (C := D) k < fusionGlobalFPDim (C := C) k ∧
      (IsSolvableFusion k D → IsSolvableFusion k C) := by
  let := j.ff.full
  let := j.ff.faithful
  let F := j.F
  have central (V : FDRep k G) (X : C) : Centralizes X (F.obj V) := by
    have h := (property_le_iff ..).mpr tr _ (image_mem j V)
    rw [centralizer,property_top,centralizerClasses_property] at h
    exact (h X trivial).symm
  let A := algebra F
  let ρ := mapAction F (functionAlgebra k G) (rightTranslation k G)
  let := (functionAlgebra_connectedEtale F).1.1
  let B := braidedFusion F central
  let := SimpleClass.fintype k (Modules F)
  let : CentralMonObj A.X := RightModules.braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful F⟩
  let := action F
  let : TensorGroupAction k G (Modules F) := GaloisAlgebra.tensorAction k A ρ
  let e := recovery F
  let : e.functor.Monoidal := comparisonMonoidal A ρ
  let : e.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f A.X))⟩
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have a := CrossedBraiding.quotient_integral int _ (EquivariantObject.dominant_forget e)
  refine ⟨Modules F,inferInstance,B,a,s.descent hp a e,?_,fun h => ?_⟩
  · rw [dim_modules F central]
    exact div_lt_self (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k C))
      (by exact_mod_cast gt)
  · exact (HaveEquivalentCenters.ofTensorEquivalence e).solvable
      (IsSolvableFusion.equivariantization k G (Modules F) h)

end CatLib.PrimeDegrees
