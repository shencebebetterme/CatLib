/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:18:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Trace

/-! # Linear independence of module characters -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace InternalTrace
section
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]

variable (ex : IsExactModuleAction C M) (split : IsSplit k M)
local notation "A" => Sigma.fst (adjoint k C M)

include ex split

/-- Realize arbitrary simultaneous values of a projective parameter at
representatives of the simple classes. -/
theorem simpleValues (T : C) [hp : Projective T]
    (v : ∀ i : SimpleClass M, T ⊙ₗ i.rep ⟶ i.rep) :
    ∃ f : T ⟶ A, ∀ i : SimpleClass M,
      (homEquiv k (adj k C M) T (identity k C M) f).app i.rep = v i := by
  let P := SimpleProjectiveCovers.choose k M
  let F := actionLeft M T
  obtain ⟨_,_⟩ := actionLeft_exact (M := M) T
  let (i : SimpleClass M) : Epi (P.π i) := (P.isCover i).epi
  let (i : SimpleClass M) : Projective (F.obj i.rep) := ex T hp _
  let j (i : SimpleClass M) := Projective.factorThru (𝟙 (F.obj i.rep)) (F.map (P.π i))
  have hj (i : SimpleClass M) : j i ≫ F.map (P.π i) = 𝟙 _ := Projective.factorThru_comp _ _
  let (i : SimpleClass M) : Projective (T ⊙ₗ i.rep) := ex T hp _
  let w (i : SimpleClass M) := Projective.factorThru (v i) (P.π i)
  obtain ⟨g,hg,_⟩ := P.existsUnique_natTrans k split F (𝟭 M) j hj w
  obtain ⟨f,hf⟩ := (homEquiv k (adj k C M) T (identity k C M)).surjective g
  refine ⟨f,fun i => ?_⟩
  erw [hf]
  have h := congrArg (· ≫ P.π i) (hg i)
  have n : F.map (P.π i) ≫ g.app i.rep = g.app (P.obj i) ≫ P.π i := g.naturality _
  erw [assoc, ← n, ← assoc, hj, id_comp] at h
  exact h.trans (Projective.factorThru_comp (v i) (P.π i))

end

variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

open FusionCenter
variable [FiniteAbelianCategory k M]

variable (t : InternalTrace k C M) (ex : IsExactModuleAction C M) (split : IsSplit k M)
local notation "A" => Sigma.fst (adjoint k C M)

include ex split

/-- Test a single irreducible character by a generalized element. -/
theorem probe (i : SimpleClass M) :
    ∃ (T : C) (f : T ⟶ A), f ≫ t.character i.rep ≠ 0 ∧
      ∀ j : SimpleClass M, j ≠ i → f ≫ t.character j.rep = 0 := by
  obtain ⟨U,g,hg⟩ := t.separates (𝟙 i.rep) (id_nonzero _)
  rw [comp_id] at hg
  obtain ⟨P⟩ := EnoughProjectives.presentation U
  let v : ∀ j : SimpleClass M, P.p ⊙ₗ j.rep ⟶ j.rep :=
    Function.update (fun _ => 0) i (P.f ⊵ₗ i.rep ≫ g)
  obtain ⟨f,hf⟩ := simpleValues ex split P.p v
  refine ⟨P.p,f,?_,fun j hj => ?_⟩
  · erw [character_comp, hf, show v i = _ from Function.update_self .., ← t.natural]
    exact fun e => hg ((cancel_epi P.f).mp (e.trans (comp_zero ..).symm))
  · erw [character_comp, hf, show v j = 0 from Function.update_of_ne hj _ _, map_zero]

/-- Shimizu, Theorem 5.11. -/
theorem independent :
    LinearIndependent k (fun i : SimpleClass M => t.character i.rep) := by
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  obtain ⟨T,f,hn,hz⟩ := t.probe ex split i
  have h := congrArg (f ≫ ·) hc
  simp only [Preadditive.comp_sum, Linear.comp_smul, comp_zero] at h
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [hz j hj, smul_zero])] at h
  exact (smul_eq_zero.mp h).resolve_right hn

end InternalTrace

end CatLib.ActionEnd
