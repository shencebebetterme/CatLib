/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:22:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidingEquivalence
public import CatLib.FusionCategory.Pointed.DualBraidings
public import CatLib.FusionCategory.Pointed.NormalUniversalGrading

/-! # Braidings on the category of module endofunctors, in left-action coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory TwistedGradedVec GroupIndicator.SubgroupMaps
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {G k : Type} [Group G] [Field k] [Fintype G] [IsAlgClosed k] [CharZero k] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)

/-- The category of right exact module endofunctors with composition. -/
abbrev moduleDual := DualModuleCategory (TwistedGradedVec ω h) (RightModules P.alg.X) k

/-- Eilenberg–Watts accounts for the reverse tensor order in the bimodule model. -/
def moduleBraidings :
    BraidedCategory (moduleDual P) ≃ {T : DoubleTriple ω // Admissible P T} :=
  (BraidingTransport.reverse (moduleDual P)).trans
    ((BraidingTransport.along (bimoduleDualReverseEquivalence k P.alg)).trans (braidings n P))

section Untwisted
attribute [local instance] FusionCenter.centerRigid FusionCategory.center Abelian.hasFiniteBiproducts
local notation "w" => (fun _ _ _ : G => (1 : kˣ))

omit [Fintype G] [IsAlgClosed k] [CharZero k] in
theorem inverse_family {K H : Subgroup G} {B : G → G → kˣ}
    (p : IsInvariantProjectiveFamily w K H B) :
    IsInvariantProjectiveFamily w K H (fun a x => (B a x)⁻¹) where
  mul ha hx hy := by
    simpa [doubleTheta,mul_comm] using congrArg Inv.inv (p.mul ha hx hy)
  invariant ha hx r s := by
    simpa [doubleTheta] using congrArg Inv.inv (p.invariant ha hx r s)

/-- The inverse character interchanges right and left actions on a fixed fibre. -/
def leftTriple (T : DoubleTriple w) : DoubleTriple w where
  K := T.K
  H := T.H
  B a x := (T.B a x)⁻¹
  normalK := T.normalK
  normalH := T.normalH
  commute := T.commute
  outside u := by rw [T.outside u,inv_one]
  rows := inverse_family T.rows
  columns := inverse_family T.columns

def leftTriples : DoubleTriple w ≃ DoubleTriple w :=
  (show Function.Involutive (leftTriple (G := G) (k := k)) from fun T => by
    apply DoubleTriple.ext <;> simp [leftTriple]).toPerm

variable (H : Subgroup G) (μ : H → H → kˣ) (law : IsSubgroupAlgebraCochain (fun _ _ _ : G => (1 : kˣ)) H μ)

/-- (T1) and (T2) are built into the untwisted triple. These are (i) and (ii)
of Theorem 5.2 using the alternating character from (20). -/
def IsParameter (T : DoubleTriple w) : Prop :=
  T.K ⊔ H = ⊤ ∧ T.H ⊔ H = ⊤ ∧
  (∀ a : H, a.val ∈ T.K → (∀ x : H, x.val ∈ T.H →
    T.B a x = μ x a / μ a x) → a = 1) ∧
  (∀ x : H, x.val ∈ T.H → (∀ a : H, a.val ∈ T.K →
    T.B a x = μ x a / μ a x) → x = 1)

def datum : SubgroupDatum (trivialAssociator (G := G) k) := ⟨H,μ,law⟩

omit [Fintype G] [IsAlgClosed k] [CharZero k] in
theorem parameter_iff (T : DoubleTriple w) :
    Admissible (datum H μ law) T ↔ IsParameter H μ (leftTriple T) := by
  have right : (∀ x : ↥(T.H ⊓ H : Subgroup G), (∀ a : ↥(T.K ⊓ H : Subgroup G),
      pairing (datum H μ law) T a x = 1) → x = 1) ↔ Separates (datum H μ law) T.swap := by
    rw [separates_iff]
    exact forall_congr' fun x => imp_congr_left (forall_congr' fun a => by
      rw [pairing_swap,inv_eq_one])
  unfold Admissible GroupIndicator.SubgroupMaps.Perfect
  erw [← separates_iff,right]
  simp only [Separates,IsParameter,datum,leftTriple,DoubleTriple.swap,inv_eq_iff_eq_inv,inv_div]

/-- Lemma 5.1 in the full-subgroup case, with the induced unit expressed
in the Morita center. Only separation on the flux side is needed. -/
theorem full_subgroup_transversal (full : H = ⊤)
    [Fintype (SimpleClass (GroupTheoreticalCategory (trivialAssociator k) H μ law))]
    (T : DoubleTriple w) :
    FusionCenter.Transversal k (centerTriples
      (by constructor <;> intros <;> rfl) (datum H μ law) T).property
      (FusionCenter.centralInductionObj k
        (𝟙_ (GroupTheoreticalCategory (trivialAssociator k) H μ law))) ↔
      ∀ a : H, a.val ∈ T.K → (∀ x : H, x.val ∈ T.H →
        (leftTriple T).B a x = μ x a / μ a x) → a = 1 := by
  refine (triple_transversal (by constructor <;> intros <;> rfl) (datum H μ law) T).trans ?_
  have eq : T.H ⊔ H = ⊤ := by rw [full,sup_top_eq]
  simp only [eq,true_and,Separates,datum,leftTriple,inv_eq_iff_eq_inv,inv_div]

/-- Nikshych, Theorem 5.2 under the paper's assumptions. Both directions
use actual braidings, and μ is any cocycle on the subgroup H. -/
def nikshych :
    BraidedCategory (moduleDual (datum H μ law)) ≃ {T : DoubleTriple w // IsParameter H μ T} :=
  (moduleBraidings (by constructor <;> intros <;> rfl) (datum H μ law)).trans
    (leftTriples.subtypeEquiv (parameter_iff H μ law))

end Untwisted
end CatLib.GroupTheoreticalCategory
