/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.LargeRanks
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Overlap
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Separation
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent
public import CatLib.FusionCategory.Center.MixedOverlap

/-! # Counting the parabolic rows and separating the duals

Mixed multiplicities come from equivariant functors. Based-ring
isomorphisms preserve the trace of the restriction Gram matrix and
hence recover the rank of the original module.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter SemisimpleModuleModel Actions
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
universe u

variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C)

namespace HeckeCenter
variable (M N : SemisimpleModuleModel.{u} ℂ C)

/-- The mixed overlap has no assumptions about the simple summands of the
category of module functors. -/
theorem mixed :
    Nat.card (SimpleClass (RightExactModuleFunctor C M.carrier N.carrier ℂ)) =
      overlap (h.partner M).m (h.partner N).m := by
  let := finite_model M
  let := finite_model N
  let := M.nonzero
  let := Fintype.ofEquiv (Fin 29) h.e
  let (X : C) : Limits.PreservesFiniteColimits (actionLeft M.carrier X) := (actionLeft_exact X).2
  let (X : C) : Limits.PreservesFiniteColimits (actionLeft N.carrier X) := (actionLeft_exact X).2
  have card := ModuleProjection.mixed_overlap ℂ (C := C)
    M.semisimple N.semisimple M.indecomposable
  rw [← card, ← h.e.sum_comp, overlap]
  exact Finset.sum_congr rfl fun b _ =>
    congrArg₂ (· * ·) (h.partner_m M b).symm (h.partner_m N b).symm

include h in
/-- There is at most one lift of either labeled rank-eight triple. -/
theorem unique_eight (r : Model) (rank : r.rank = 8) : Subsingleton (H.Fiber r) := by
  apply H.subsingleton_fiber
  rintro P Q ⟨f,hf⟩ ⟨g,hg⟩
  let := finite_model P
  let := finite_model Q
  let := SimpleClass.fintype ℂ P.carrier
  let := SimpleClass.fintype ℂ Q.carrier
  exact r.unique_eight_of_overlap H.e H.unit H.sd H.fusion P.semisimple Q.semisimple
    P.indecomposable Q.indecomposable rank f hf g hg (h.partner P).fixed (h.partner Q).fixed
    (h.heckeRank_partner H P) (h.heckeRank_partner H Q) (h.mixed P Q)

section Separation
variable {D B : Type*} [Category* D] [Category* B] [FusionCategory ℂ D] [FusionCategory ℂ B]
    (p : MoritaDualEquivalence (C := C) (D := D) ℂ M.carrier)
    (q : MoritaDualEquivalence (C := C) (D := B) ℂ N.carrier)

include H h p q in
/-- Table 1 is separated by the based rings of the duals alone.
Neither the dual dimensions nor any fusion coefficients are assumed. -/
theorem rank_of_based_iso (e : SimpleClass D ≃ SimpleClass B)
    (f : ∀ i j k, fusionMultiplicity ℂ i.rep j.rep k.rep =
      fusionMultiplicity ℂ (e i).rep (e j).rep (e k).rep) :
    Nat.card (SimpleClass M.carrier) = Nat.card (SimpleClass N.carrier) := by
  rw [← h.along_rank H p (exactAction M), ← h.along_rank H q (exactAction N)]
  exact congrArg heckeRank ((h.along p (exactAction M)).eq_of_based_iso
    (h.along q (exactAction N)) e f)

end Separation

include H h in
theorem rank_of_same_dual {x y : ModuleClass C}
    (eq : dualClass ℂ C x = dualClass ℂ C y) : moduleClassRank x = moduleClassRank y := by
  induction x, y using Quotient.inductionOn₂ with
  | _ P Q =>
    obtain ⟨E,lin,⟨mon⟩⟩ := FusionModel.tensorClass_eq.mp
      (show P.partner.tensorClass = Q.partner.tensorClass from eq)
    let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
    apply h.rank_of_based_iso H P Q P.comparison Q.comparison (SimpleClass.equivOfEquivalence E)
    intro i j k
    let a := SimpleClass.mapRepIso E.functor
    exact ((fusionMultiplicity_congr ℂ (a i) (a j) (a k)).trans
      (fusionMultiplicity_map ℂ E.functor i.rep j.rep k.rep)).symm

include h in
theorem count_eight (two : Model.r2.HasLift H.e) (r : Model) (rank : r.rank = 8) :
    Nat.card (H.Fiber r) = 1 := by
  obtain ⟨a,b,_⟩ := Model.lifts_of_two H.e H.unit H.sd H.fusion two
  refine Nat.card_eq_one_iff_unique.mpr ⟨h.unique_eight H _ rank,
    (H.nonempty_fiber_iff _).mpr ?_⟩
  cases r <;> first | assumption | contradiction

include h in
/-- From the rank-two and rank-ten algebras, all other terms outside
the two small fibers are determined. -/
theorem count_outside_two_four (two : Model.r2.HasLift H.e) (ten : Model.r10.HasLift H.e) :
    Nat.card (ModuleClass C) = Nat.card (H.Fiber .r2) + Nat.card (H.Fiber .r4) + 7 := by
  let := h.no_six H
  have zero : Nat.card (H.Fiber .r6) = 0 := by simp
  rw [H.count_modules, zero,
    h.count_eight H two .r8 rfl, h.count_eight H two .r8' rfl,
    H.count_large_of_ten ten .r10 (by decide), H.count_large_of_ten ten .r12 (by decide),
    H.count_large_of_ten ten .r16 (by decide), H.count_large_of_ten ten .r16' (by decide)]

end HeckeCenter
end CatLib.MoritaClassification
