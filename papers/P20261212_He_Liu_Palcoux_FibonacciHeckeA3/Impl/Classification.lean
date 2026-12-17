/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Cardinalities
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Exchange
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwistedFixed
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Profiles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Invertibles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Blocks

/-! # The two class counts and the exceptional tensor class

The inputs for the counts are the marked rules and modular data,
endpoint reversal, one rank-two action, and the transported
coordinates of §§8 and 9. No count, completeness of a table of
representatives or equivalence of duals is an input.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory Actions SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The classification conclusions for the Hecke category. -/
structure Classification (C : Type) [Category.{0} C] [FusionCategory ℂ C] : Prop where
  eleven : Nat.card (ModuleClass C) = 11
  seven : Nat.card (moritaClass ℂ C) = 7
  counts : ∀ r : Row, Nat.card (RankFiber C r.moduleRank) = r.count
  duals : ∀ x y : ModuleClass C,
    dualClass ℂ C x = dualClass ℂ C y ↔ moduleClassRank x = moduleClassRank y
  rows : ∃ e : Row ≃ ↥(moritaClass ℂ C), ∀ r x,
    (e r).val = dualClass ℂ C x ↔ r.moduleRank = moduleClassRank x
  ranks : ∀ M : SemisimpleModuleModel.{0} ℂ C, ∃! r : Row,
    r.moduleRank = Nat.card (SimpleClass M.carrier) ∧
    r.rank = Nat.card (SimpleClass M.partner.carrier)
  profiles : ∀ (M : SemisimpleModuleModel.{0} ℂ C) (r : Row),
    Nat.card (SimpleClass M.carrier) = r.moduleRank → ∃ e, r.Realizes (C := M.partner.carrier) e
  invertibles : ∀ M : SemisimpleModuleModel.{0} ℂ C,
    Nat.card {j : SimpleClass M.partner.carrier // IsTensorInvertible j.rep} =
      if Nat.card (SimpleClass M.carrier) = 4 ∨ Nat.card (SimpleClass M.carrier) = 16
      then 2 else 1
  commutes : ∀ M : SemisimpleModuleModel.{0} ℂ C,
    (∀ a b : GrothendieckRing M.partner.carrier, a * b = b * a) ↔ Nat.card (SimpleClass M.carrier) = 10
  separated : ∀ M N : SemisimpleModuleModel.{0} ℂ C,
    ∀ e : SimpleClass M.partner.carrier ≃ SimpleClass N.partner.carrier,
    (∀ i j k, fusionMultiplicity ℂ i.rep j.rep k.rep =
      fusionMultiplicity ℂ (e i).rep (e j).rep (e k).rep) →
    M.partner.tensorClass = N.partner.tensorClass

namespace HeckeCenter
variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C) {F : C ⥤ C} [F.Monoidal] [F.IsEquivalence]
    [F.Linear ℂ] [F.Additive] (swap : H.Reverses F)
    {M : SemisimpleModuleModel.{0} ℂ C} (hm : H.Lifts M .r2)
attribute [local instance] HeckeRules.mixedFusion
open MonoidalOpposite
local instance comparisonRigid : RigidCategory (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ :=
  (HeckeRules.mixedFusion M).rigid

include h swap hm

theorem theorem8_3 (cells : X5Presentations M) :
    Nat.card (H.Fiber .r4) = 2 ∧
      ∀ N : SemisimpleModuleModel.{0} ℂ C, H.Lifts N .r4 →
        moduleClass N ≠ moduleClass (N.restrict F) := by
  have ne : moduleClass M ≠ moduleClass (M.restrict F) :=
    h.restrict_ne_joint H F swap hm
  obtain ⟨e,R,tb,_⟩ := h.mixed_exceptional H hm
  obtain ⟨N,hn⟩ := h.proposition8_2 H hm R (cells e R.dim) (Exceptional.right_five tb)
  exact ⟨h.count_four_of_lift H F swap hm ne cells hn,
    fun _ a => h.exchange_four_ne H F swap hm ne a⟩

/-- The categorical counts of Theorem 1.1 from the indicated inputs. -/
theorem classification_of_cells (cells : X5Presentations M)
    {V : RankTen.Vertices (H.e 18).rep (H.e 21).rep} (paths : V.Cells) :
    Classification C := by
  have ne : moduleClass M ≠ moduleClass (M.restrict F) :=
    h.restrict_ne_joint H F swap hm
  obtain ⟨e,R,tb,_⟩ := h.mixed_exceptional H hm
  obtain ⟨N,hn⟩ := h.proposition8_2 H hm R (cells e R.dim) (Exceptional.right_five tb)
  have ten := RankTen.theorem9_1_exists H.e H.unit H.fusion paths
  have counts := h.table_counts H F swap hm ne cells hn ten
  have duals := h.dual_iff_rank H F swap hm ne cells
  refine ⟨h.eleven H F swap hm ne cells hn ten, h.seven H F swap hm ne cells hn ten,
    counts, duals, h.dual_bijection H F swap hm ne cells ?_,
    fun P => h.ranks H P.comparison (exactAction P), h.partner_profile H,
    h.partner_invertibles H, ?_, ?_⟩
  · intro r
    apply (Nat.card_pos_iff.mp _).1
    rw [counts]
    cases r <;> decide
  · intro P
    rw [(h.partner P).commutes_iff_ten, h.heckeRank_partner H P]
  · intro P Q g eq
    exact (duals (moduleClass P) (moduleClass Q)).mpr
      (h.rank_of_based_iso H P Q P.comparison Q.comparison g eq)

/-- Once the principal even part has been obtained as the dual of
the rank-two action, any Morita partner of it with the other even
part's rank and noncommutativity is tensor equivalent to it. -/
theorem even_parts (P Q : FusionModel.{0,0,0} ℂ)
    (t : MoritaDualEquivalence (C := C) (D := P.carrier) ℂ M.carrier)
    (odd : AreCategoricallyMoritaEquivalent.{0,0} ℂ P.carrier Q.carrier)
    (seven : Nat.card (SimpleClass Q.carrier) = 7)
    (nc : ∃ a b : GrothendieckRing Q.carrier, a * b ≠ b * a) :
    ∃ e : P.carrier ≌ Q.carrier, e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  have ne : moduleClass M ≠ moduleClass (M.restrict F) :=
    h.restrict_ne_joint H F swap hm
  have b : AreCategoricallyMoritaEquivalent.{0,0} ℂ C P.carrier :=
    ⟨M.carrier,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      exactAction M,⟨t⟩⟩
  exact FusionModel.tensorClass_eq.mp ((M.dualClass_eq (D := P) t).symm.trans
    (h.exceptional_class H F swap hm ne Q (b.trans odd) seven nc).symm)

end HeckeCenter
end CatLib.MoritaClassification
