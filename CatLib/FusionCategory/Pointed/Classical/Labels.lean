/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:33:59 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.SplitRealization
public import CatLib.FusionCategory.Pointed.Classical.TwoForms
public import CatLib.FusionCategory.Center.GrassmannianOrder

/-! # Coordinates on the orbit of the representation category -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.Grassmannian
open CategoryTheory FusionCenter DoubleTriple SubgroupDatum ScalarCocycle
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
variable {G k : Type} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "S₀" => canonicalCopy (𝕜 := k) G
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "O" => representationOrbit (𝕜 := k) G
local notation "S" => MulAction.stabilizer (BraidedAutEquivClass k (Center (Untwisted k G))) (Subtype.val (canonicalCopy (𝕜 := k) G))

local notation "F" => lagrangianClassification (trivialTwist k G) (trivial_normalized (𝕜 := k) G)

def label (s : O) : DoubleTriple w :=
  ((F).symm ⟨s.val,RepCopy.lagrangian s.property⟩).val

theorem alt (s : O) : (label s).Alternating :=
  ((F).symm ⟨s.val,RepCopy.lagrangian s.property⟩).property

theorem read (s : O) : (label s).subcategory (h₀) = s.val :=
  congrArg Subtype.val ((F).apply_symm_apply ⟨s.val,RepCopy.lagrangian s.property⟩)

theorem injective : Function.Injective (label (k := k) (G := G)) := by
  intro s t e
  exact Subtype.ext ((read s).symm.trans (by rw [e,read]))

theorem label_eq (s : O) {P : DoubleTriple w} (hp : P.Alternating)
    (e : s.val = P.subcategory (h₀)) : label s = P :=
  congrArg Subtype.val ((F).injective
    (show (F) ⟨label s,alt s⟩ = (F) ⟨P,hp⟩ from Subtype.ext ((read s).trans e)))

theorem base :
    label (show O from S₀) = diagonal kˣ (⊥ : Subgroup G) :=
  label_eq _ (diagonal_alternating _ _) (canonical_diagonal k G)

theorem bot (s : O) : (label s).K = ⊥ ↔ s.val = (S₀).val := by
  constructor
  · intro e
    have c : IsCyclic (label s).K := by rw [e]; infer_instance
    let := (label s).normalK
    rw [← read s,(alt s).eq_diagonal,canonical_diagonal]
    congr 1
    exact DoubleTriple.ext e e rfl
  · intro e
    have t : s = (show O from S₀) := Subtype.ext e
    rw [t,base]
    rfl

theorem induce (p : MulAut G) (j : scalarCocycles G kˣ) (s : O) :
    (∀ a, a ∈ (label (inductionClass p j • s)).K ↔ p a ∈ (label s).K) ∧
    ∀ a ∈ (label (inductionClass p j • s)).K, ∀ b ∈ (label (inductionClass p j • s)).K,
      (label (inductionClass p j • s)).B a b = ratio j a b * (label s).B (p a) (p b) := by
  obtain ⟨Q,hq,e,h,t⟩ := induction_action p j _ (alt s)
  rw [read] at e
  rw [label_eq (inductionClass p j • s) hq e]
  exact ⟨h,t⟩

theorem fixed_cyclic (s : O) [IsCyclic (label s).K]
    (stable : ∀ p : MulAut G, ∀ a, p a ∈ (label s).K ↔ a ∈ (label s).K)
    (u : A) (hu : u ∈ S) : u • s = s := by
  obtain ⟨p,j,rfl⟩ := (mem_stabilizer_iff_parameters _).mp hu
  have e : (label (inductionClass p j • s)).K = (label s).K :=
    Subgroup.ext fun a => ((induce p j s).1 a).trans (stable p a)
  have c : IsCyclic (label (inductionClass p j • s)).K := by rw [e]; infer_instance
  apply injective
  apply DoubleTriple.ext e ((alt _).subgroups.symm.trans (e.trans (alt _).subgroups))
  funext a b
  rw [(alt _).cyclic,(alt _).cyclic]

end CatLib.TwistedGradedVec.Grassmannian