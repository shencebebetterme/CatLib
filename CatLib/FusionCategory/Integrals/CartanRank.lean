/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:42:00 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.CartanObstruction
public import CatLib.CategoryTheory.Abelian.ProbeCover

/-! # Cartan rank with a symmetric form on the projective covers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category ProjectiveTrace
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] [Fintype (SimpleClass C)]
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    {D : C} (d : IsTensorInvertible D) (v : Normalization k a D)
    (P : SimpleProjectiveCovers C) (T : SymmetricForm k P)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "U" => 𝟙_ (RightExactLinearFunctor k C C)
local notation "Z" => integrated k a (Normalization.element v) (A)

def cartanCoordinates : (𝟙_ C ⟶ Z) →ₗ[k] (SimpleClass C → k) :=
  (measure T).comp ((centralElements k a).toLinearMap.comp
    (Linear.rightComp k (𝟙_ C) (inclusion k a v.element (A))))

include d in
theorem cartanCoordinates_injective : Function.Injective (cartanCoordinates k a v P T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  let f := b ≫ inclusion k a v.element (A)
  obtain ⟨R,hR,i,j,e⟩ := (projective_center_iff k a d v f).mpr ⟨b,rfl⟩
  have eq : measure T (i ≫ j) = 0 := by rw [e]; exact hb
  apply (cancel_mono (inclusion k a v.element (A))).mp
  rw [zero_comp]
  apply (centralElements k a).injective
  rw [map_zero]
  exact e.symm.trans (measure_detects T i j eq)

include d in
theorem cartanCoordinates_range :
    LinearMap.range (cartanCoordinates k a v P T) =
      Submodule.span k (Set.range (cartanOver k P).transpose.col) := by
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    let f := b ≫ inclusion k a v.element (A)
    obtain ⟨R,hR,i,j,e⟩ := (projective_center_iff k a d v f).mpr ⟨b,rfl⟩
    obtain ⟨q,t⟩ := split_factor k P i j
    change measure T (centralElements k a f) ∈ _
    rw [← e,t,map_sum]
    apply Submodule.sum_mem
    intro l _
    obtain ⟨r,h⟩ := measure_probe T l (q l)
    have w : measure T (q l ≫ ProjectiveTrace.evaluate (P := P) l) =
        r • (cartanOver k P).transpose.col l := funext h
    rw [w]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨l,rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    let g : U ⟶ U := coevaluate T i ≫ ProjectiveTrace.evaluate (P := P) i
    let f := (centralElements k a).symm g
    have t : centralElements k a f = g := LinearEquiv.apply_symm_apply _ _
    have through : ThroughProjective (centralElements k a f) := by
      rw [t]
      exact ⟨_,ProjectiveEvaluation.projective k (P.obj i) (P.obj i),
        coevaluate T i,ProjectiveTrace.evaluate (P := P) i,rfl⟩
    obtain ⟨b,hb⟩ := (projective_center_iff k a d v f).mp through
    refine ⟨b,?_⟩
    change measure T (centralElements k a (b ≫ inclusion k a v.element (A))) = _
    rw [hb,t]
    exact funext (measure_coevaluate T i)

include d T in
/-- A sufficient correction to Shimizu, Theorem 5.8. All ranks are in k.
No semisimplicity or characteristic restriction is used. -/
theorem cartan_rank_of_symmetric :
    Module.finrank k (𝟙_ C ⟶ Z) = (cartanOver k P).rank := by
  rw [(LinearEquiv.ofInjective _ (cartanCoordinates_injective k a d v P T)).finrank_eq,
    cartanCoordinates_range k a d v P T,← Matrix.rank_eq_finrank_span_cols,Matrix.rank_transpose]

end CatLib.FusionCenter.Integrals
