/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:41:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeEvaluation
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # A projective presentation of the identity by evaluation -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveTrace
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]

open FiniteCopower ProjectiveEvaluation
attribute [local instance] Abelian.hasFiniteBiproducts
variable (P : SimpleProjectiveCovers C)
local notation "J" => SimpleClass C
local notation "U" => 𝟙_ (RightExactLinearFunctor k C C)

theorem zero_on_covers {Y : RightExactLinearFunctor k C C} (z : U ⟶ Y)
    (hz : ∀ i, z.hom.app (P.obj i) = 0) : z = 0 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  change z.hom.app X = 0
  by_contra nz
  let f := z.hom.app X
  have nonzero : ¬ IsZero (Abelian.image f) := fun w => nz (by
    change f = 0
    rw [← Abelian.image.fac f,w.eq_zero_of_src (Abelian.image.ι f),comp_zero])
  obtain ⟨i,q,eq⟩ := (LocallyFinite.finite_length (k := k) _).exists_epi_simple nonzero
  let t : P.obj i ⟶ X := Projective.factorThru (P.π i) (Abelian.factorThruImage f ≫ q)
  have e : t ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).mp
    rw [assoc,Abelian.image.fac,zero_comp]
    change (U).obj.map t ≫ z.hom.app X = 0
    rw [z.hom.naturality,hz,zero_comp]
  let := (P.isCover i).epi
  apply Simple.not_isZero i.rep
  apply IsZero.of_epi_eq_zero (P.π i)
  rw [← Projective.factorThru_comp (P.π i) (Abelian.factorThruImage f ≫ q),
    ← assoc,e,zero_comp]

variable [Fintype (SimpleClass C)]
abbrev probes (i : SimpleClass C) := probe k (P.obj i) (P.obj i)
def presentation : (⨁ probes k P) ⟶ U :=
  biproduct.desc fun i => evaluate (P := P) i

instance presentation_epi : Epi (presentation k P) := by
  apply Preadditive.epi_of_cancel_zero
  intro Y z e
  apply zero_on_covers k P z
  intro i
  have h := congrArg (biproduct.ι (probes k P) i ≫ ·) e
  rw [← assoc,presentation,biproduct.ι_desc,comp_zero] at h
  have t : (evaluate (k := k) (P := P) i).hom.app (P.obj i) ≫ z.hom.app (P.obj i) = 0 :=
    congrArg (fun f : probes k P i ⟶ Y => f.hom.app (P.obj i)) h
  erw [← id_comp (z.hom.app (P.obj i)),← column_evaluate (k := k) (P := P) i (P.obj i)
    (𝟙 (P.obj i)),assoc,t,comp_zero]

/-- A factorization through any projective is a sum of factorizations
through the probes at the individual projective covers. -/
theorem split_factor {R : RightExactLinearFunctor k C C} [Projective R] (f : U ⟶ R) (g : R ⟶ U) :
    ∃ q : ∀ i, U ⟶ probes k P i, f ≫ g = ∑ i, q i ≫ evaluate (P := P) i := by
  let r := f ≫ Projective.factorThru g (presentation k P)
  refine ⟨fun i => r ≫ biproduct.π (probes k P) i,?_⟩
  calc
    _ = r ≫ presentation k P := by unfold r; rw [assoc,Projective.factorThru_comp]
    _ = r ≫ 𝟙 _ ≫ presentation k P := by rw [id_comp]
    _ = _ := by
      rw [← biproduct.total,Preadditive.sum_comp,Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [presentation,assoc,biproduct.ι_desc]

variable {k P} (T : SymmetricForm k P) [IsAlgClosed k]

/-- On the projective center the traces on covers alone separate elements. -/
theorem measure_detects {R : RightExactLinearFunctor k C C} [Projective R]
    (f : U ⟶ R) (g : R ⟶ U) (h : measure T (f ≫ g) = 0) : f ≫ g = 0 := by
  obtain ⟨q,e⟩ := split_factor k P f g
  apply zero_on_covers k P
  intro j
  apply test_ext T j
  intro b
  change test T j b (f ≫ g) = 0
  obtain ⟨r,t⟩ := test_of_measure T j b
  have eq : test T j b (f ≫ g) = r * measure T (f ≫ g) j := by
    rw [e,map_sum,map_sum,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => t i (q i)
  rw [eq,h,Pi.zero_apply,mul_zero]

end CatLib.ProjectiveTrace
