/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:25:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveMonadic

/-! # Finiteness of categories of right exact linear functors -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [LocallyFinite k M] [Abelian N] [Linear k N]
    (P : M) [Projective P] (p : IsSeparator P)
local notation "R" => RightExactLinearFunctor k M N

omit [Projective P] in
instance ev_additive : (ev k N P).Additive where map_add := by intros; rfl

omit [Projective P] in
instance ev_linear : (ev k N P).Linear k where map_smul := by intros; rfl

include p in
theorem probe_separator {Q : N} (q : IsSeparator Q) :
    IsSeparator (probe k P Q) := by
  let := faithful k (N := N) P p
  exact q.leftAdjoint_obj (adj k N P)

include p in
omit [Projective P] in
theorem locallySmall : LocallySmall.{v} (R) := by
  let := faithful k (N := N) P p
  exact locallySmall_of_faithful (ev k N P)

end CatLib.ProjectiveEvaluation

namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] (M N : Type*) [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M] [Abelian N] [Linear k N]
local notation "R" => RightExactLinearFunctor k M N

/-- Kernels in the category of right exact linear functors exist by
monadicity of evaluation. Cokernels are computed objectwise. -/
@[instance_reducible] def abelian : Abelian (R) := by
  let gen := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let G := gen.choose
  letI : Projective G := gen.choose_spec.1
  have g : IsSeparator G := gen.choose_spec.2
  letI := faithful k (N := N) G g
  letI := reflects k (N := N) G g
  exact abelianOfConservativeRightAdjoint (adj k N G)

variable [FiniteAbelianCategory k N]

/-- Finiteness of both categories implies finiteness of Rex(M,N).
A pair of projective generators yields a single generating Yoneda probe. -/
theorem finiteAbelian :
    letI := abelian k M N
    FiniteAbelianCategory k (R) := by
  let := abelian k M N
  obtain ⟨G,_,g⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  obtain ⟨Q,_,q⟩ := FiniteAbelianCategory.exists_projective_separator (C := N) k
  let := faithful k (N := N) G g
  let := (adj k N G).isRightAdjoint
  let : LocallyFinite k (R) := {
    hom_finite := fun X Y =>
      FiniteDimensional.of_injective ((ev k N G).mapLinearMap k) (ev k N G).map_injective
    finite_length := HasFiniteLength.of_faithful_exact k (ev k N G) }
  let := projective k G Q
  exact FiniteAbelianCategory.ofProjectiveSeparator k (probe k G Q) (probe_separator k G g q)

end CatLib.ProjectiveEvaluation
