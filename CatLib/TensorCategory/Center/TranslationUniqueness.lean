/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:16:41 +08:00
-/
module

public import CatLib.TensorCategory.Center.TranslationConjugacy
public import CatLib.TensorCategory.Module.MoritaBimoduleTransport
public import CatLib.TensorCategory.Center.TranslationIntertwiner

/-! # Uniqueness of a Morita realization of a prescribed equivalence of centers -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {B : Type*} [Category* B] [FiniteTensorCategory k B]
    {M N : Type*} [Category.{v} M] [Category.{v} N] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    (e : MoritaDualEquivalence (C := C) (D := B) k M)
    (d : MoritaDualEquivalence (C := C) (D := B) k N)
    (H : Center C ⥤ Bᴹᵒᵖ) [H.Monoidal]
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
local notation "R" => e.equiv.functor
local notation "S" => d.equiv.functor
local notation "J" => centerAction C M k
local notation "L" => centerAction C N k
local notation "U" => Center.forget (DualModuleCategory C M k)
local notation "V" => Center.forget (DualModuleCategory C N k)

/-- The common central action determines the bimodule category. First
reconstruct the left module. The discrepancy of its right action from
the prescribed one is then removed by an invertible module functor. -/
theorem equivalent_of_common_action
    (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (hx : IsIndecomposableModuleCategory k C M) (hy : IsIndecomposableModuleCategory k C N)
    (p : MonoidallyIsomorphic ((J) ⋙ U) (H ⋙ R))
    (q : MonoidallyIsomorphic ((L) ⋙ V) (H ⋙ S)) :
    letI := e.rightAction
    letI := e.bimoduleCategory
    letI := d.rightAction
    letI := d.bimoduleCategory
    Nonempty (BimoduleCategoryEquivalence C B M N) := by
  obtain ⟨T,lin,m,hm,⟨s⟩⟩ := intertwiner_of_common_action e d H p q ex ey hx hy
  let a := e.transport T
  let i := (e.transportComparison T).equivalence
  obtain ⟨j⟩ := MoritaDualEquivalence.equivalent_of_intertwiner a d hm s
  exact ⟨@BimoduleCategoryEquivalence.trans C B M N _ _ _ _ _ _ _ _
    e.rightAction a.rightAction e.bimoduleCategory a.bimoduleCategory
    N _ _ d.rightAction d.bimoduleCategory i j⟩

/-- Theorem 4.1, injectivity in the exact module presentation. -/
theorem equivalent_of_center
    (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (P : Center C ⥤ Center Bᴹᵒᵖ) [P.Monoidal]
    (p : MonoidallyIsomorphic (J) (P ⋙ FusionCenter.mapEquivalence (R)))
    (q : MonoidallyIsomorphic (L) (P ⋙ FusionCenter.mapEquivalence (S))) :
    letI := e.rightAction
    letI := e.bimoduleCategory
    letI := d.rightAction
    letI := d.bimoduleCategory
    Nonempty (BimoduleCategoryEquivalence C B M N) := by
  refine equivalent_of_common_action e d (P ⋙ Center.forget Bᴹᵒᵖ) ex ey
    (e.indecomposable_of_finiteTensor ex) (d.indecomposable_of_finiteTensor ey) ?_ ?_
  · exact (p.whiskerRight _).trans <| (assoc _ _ _).trans <|
      ((FusionCenter.induction_forget (R)).whiskerLeft P).trans (assoc _ _ _).symm
  · exact (q.whiskerRight _).trans <| (assoc _ _ _).trans <|
      ((FusionCenter.induction_forget (S)).whiskerLeft P).trans (assoc _ _ _).symm

end CatLib.CentralEnd
