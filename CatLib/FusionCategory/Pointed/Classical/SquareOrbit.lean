/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:38:47 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.KleinOrbit
public import CatLib.FusionCategory.Pointed.Classical.Singleton
public import CatLib.GroupTheory.OrderEight.DihedralSupports

/-! # The representation orbit for the group of the square -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup CategoryTheory FusionCenter TwistedGradedVec TwistedGradedVec.SubgroupDatum
open TwistedGradedVec.Grassmannian DoubleTriple ScalarCocycle
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
local notation "D" => DihedralGroup 4
local notation "τ" => translation (1 : ZMod 4)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k (DihedralGroup 4)))
local notation "S₀" => canonicalCopy (𝕜 := k) (DihedralGroup 4)
local notation "h₀" => trivialTwist k (DihedralGroup 4)
local notation "O" => representationOrbit (𝕜 := k) (DihedralGroup 4)
local notation "S" => MulAction.stabilizer (A) (Subtype.val (S₀))
local notation "R" => rotations 4

variable (k) in
theorem even_pair : Klein k evenKlein := by
  refine ⟨sr 0,?_,r 2,?_,detects_pair k (n := 2) 0,even_mem⟩ <;> rw [even_mem] <;> decide

variable (k) in
theorem odd_pair : Klein k oddKlein := by
  refine ⟨sr 1,?_,r 2,?_,detects_pair k (n := 2) 1,odd_mem⟩ <;> rw [odd_mem] <;> decide

variable (k) in
theorem exists_even : ∃ s : O, label s = diagonal kˣ evenKlein :=
  (even_pair k).point ⟨parityMap,parity_idem,fun _ => Iff.rfl⟩

variable (k) in
theorem exists_rotation : ∃ s : O, label s = diagonal kˣ (R) := by
  obtain ⟨u,e⟩ := realize k (U := R) (W := ⊥) (inf_bot_eq _) (sup_bot_eq _)
  exact ⟨u • (show O from S₀),label_eq _ (diagonal_alternating _ _) e⟩

theorem rotation_fixed {s : O} (h : (label s).K = R) (u : A) (hu : u ∈ S) : u • s = s := by
  have : IsCyclic (label s).K := by rw [h]; infer_instance
  apply fixed_cyclic s _ u hu
  rw [h]
  exact preserves_rotation

theorem square_supports (s : O) : (label s).K = ⊥ ∨ (label s).K = R ∨
    (label s).K = evenKlein ∨ (label s).K = oddKlein := by
  let := (label s).normalK
  let := (alt s).abelian
  rcases supports (label s).K with e|e|e
  · exact .inl e
  · have : IsCyclic (label s).K := by
      apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers (r (2 : ZMod 4)))
      intro x hx
      rcases (e x).mp hx with rfl|rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    exfalso
    apply exclude_center (k := k) _ e
    rw [← (alt s).eq_diagonal,Grassmannian.read]
    exact s.property
  exact .inr e

theorem rotation_unique {s t : O} (h : (label s).K = R) (e : (label t).K = R) : s=t := by
  have : IsCyclic (label s).K := by rw [h]; infer_instance
  have : IsCyclic (label t).K := by rw [e]; infer_instance
  apply Grassmannian.injective
  apply DoubleTriple.ext (h.trans e.symm)
    ((alt s).subgroups.symm.trans (h.trans (e.symm.trans (alt t).subgroups)))
  funext a b
  rw [(alt s).cyclic,(alt t).cyclic]

theorem square_move {s t : O} (e : (label s).K = evenKlein)
    (n : (label t).K ≠ ⊥) (l : (label t).K ≠ R) :
    ∃ u : A, u ∈ S ∧ u • s = t := by
  rcases square_supports t with h|h|h|h
  · contradiction
  · contradiction
  · exact (even_pair k).move e h
  let v : A := inductionClass (τ) (1 : scalarCocycles (D) kˣ)
  have f : (label (v • s)).K = oddKlein := by
    ext x
    exact ((induce (τ) 1 s).1 x).trans (by rw [e]; rfl)
  obtain ⟨u,hu,t'⟩ := (odd_pair k).move f h
  have hv : v ∈ S := (mem_stabilizer_iff_parameters v).mpr ⟨_,_,rfl⟩
  exact ⟨u*v,Subgroup.mul_mem _ hu hv,(mul_smul _ _ _).trans t'⟩

end CatLib.Dihedral