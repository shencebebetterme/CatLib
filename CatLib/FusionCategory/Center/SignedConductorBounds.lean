/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:44:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeInvolutionRows
public import CatLib.FusionCategory.Center.CyclotomicDiagonals
public import CatLib.Modular.SignedFourierBounds

/-! # Conductor bounds for a negative central involution

The proof applies to a spherical category with a negative central involution.
For a balanced sphericalization the two families of characters are those
of its ordinary and signed quotients and the quotient codegrees are half
the cover codegrees. Simple objects may have distinct duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.NegativeCentralInvolution
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit CongruenceProjection
open scoped MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    {p : PivotalStructure C} (hs : p.IsSpherical) (Z : NegativeCentralInvolution p)
local notation "L" => SimpleClass (Center C)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "D" => ∑ a : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep a) ^ 2

/-- Lemma 3.6. For the character `η` on the dimension-field orbit, lifted
to the Dirichlet character `ξ`, the ordinary and signed sums obey both
bounds. The cover codegree divided by two is the quotient codegree. -/
theorem ordinary_signed_conductor_bounds {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N := N) (fun b => (twistScalar ℂ r b)⁻¹) (centerNormalizedS p r))
    (γ : (ZMod N)ˣ → ℂ ≃+* ℂ)
    (diagonal_action : ∀ (u : (ZMod N)ˣ) (b w : L),
      M.action (inversion (ZMod N)) (M.action (diagonal u⁻¹) (basisVector b)) w =
        γ u (centerNormalizedS p r b w)) {G O I : Type*} [Fintype G] [Fintype O] [Fintype I]
    (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter p))
    (χ : O ⊕ I → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ)
    (ordinary : ∀ o, χ (.inl o) (GrothendieckRing.of Z.obj.1)=1)
    (signed : ∀ i, χ (.inr i) (GrothendieckRing.of Z.obj.1)= -1)
    (ξ : DirichletCharacter ℂ N) (η : G → ℂ) (unit : ∀ g, ‖η g‖=1)
    (orbit : ∀ u : (ZMod N)ˣ, ∃ π : Equiv.Perm G, (∀ g, η g = ξ u * η (π g)) ∧
      ∀ g (W : L), γ u (σ g (pivotalDimension ℂ p W.rep.1 / D)) =
        σ (π g) (pivotalDimension ℂ p W.rep.1 / D)) :
    let wt (i : O ⊕ I) := ‖∑ g, η g * (σ g (dualCodegree (χ i) / 2))⁻¹‖ ^ 2
    let Fplus := ∑ o : O, wt (.inl o)
    let Fminus := ∑ i : I, wt (.inr i)
    Fminus + 2 * Fplus ≤ 4 * Fintype.card G / ξ.conductor ∧
      Fminus ≤ Fintype.card G * ((ξ.conductor.gcd 4 : ℝ) / ξ.conductor) ∧
      Fplus ≤ Fintype.card G * ((ξ.conductor.gcd 4 : ℝ) / ξ.conductor) := by
  classical
  intro wt plus minus
  let J := tensorSimplePerm Z.obj Z.square
  let S (b w : L) := (r).sMatrix ℂ b w / D
  obtain ⟨B,A,ib,ia,rows,tB,tA,block⟩ := exists_galois_sign_blocks hs Z σ distinct χ inj
  let BB : Bool × G ↪ L := ⟨signLabel Z fun g => (B g).1,ib⟩
  let AA : Bool × (O ⊕ I) ↪ L := ⟨signLabel Z fun i => (A i).1,ia⟩
  have move (u : (ZMod N)ˣ) : ∃ π : Equiv.Perm G, (∀ g, η g = ξ u * η (π g)) ∧
      ∀ b g, M.action (diagonal u⁻¹) (basisVector (BB (b,g))) = basisVector (BB (b,π g)) := by
    obtain ⟨π,weight,perm⟩ := orbit u
    refine ⟨π,weight,fun b g => ?_⟩
    apply (M.action (inversion (ZMod N))).injective
    ext W
    rw [diagonal_action,M.inversion_coord]
    cases b
    · change γ u (S (B g).1 W) = S (B (π g)).1 W
      exact (congrArg (γ u) (rows g W).1).trans ((perm g W).trans (rows (π g) W).1.symm)
    · change γ u (S (J (B g).1) W) = S (J (B (π g)).1) W
      dsimp only [S,J]
      rw [(rows g W).2.2,(rows (π g) W).2.2]
      rcases (rows g W).2.1 with eq|eq <;> rw [eq] <;> simpa [neg_div] using
        (show γ u (σ g (pivotalDimension ℂ p W.rep.1 / D)) =
            σ (π g) (pivotalDimension ℂ p W.rep.1 / D) from perm g W)
  let f g i := (σ g (dualCodegree (χ i)))⁻¹
  let z i := ∑ g, η g * f g i
  have weights i : wt i = 4 * ‖z i‖^2 := by
    have eq : (∑ g, η g * (σ g (dualCodegree (χ i) / 2))⁻¹) = (2:ℂ) * z i := by
      rw [show (2:ℂ) * z i = ∑ g, 2 * (η g * f g i) from Finset.mul_sum ..]
      apply Finset.sum_congr rfl
      intro g _
      simp [f,div_eq_mul_inv,mul_comm,mul_left_comm,map_ofNat]
    change ‖_‖^2 = _
    rw [eq,norm_mul,mul_pow]
    norm_num
  have bounds := M.signed_fourier_bounds BB AA
    (fun g => by
      change (twistScalar ℂ r (B g).1)⁻¹=1 ∧ (twistScalar ℂ r (J (B g).1))⁻¹^2=1
      dsimp only [J]; rw [(tB g).1,(tB g).2]; norm_num)
    (fun i => by change (twistScalar ℂ r (A i).1)⁻¹=1; simp [(tA i).1])
    (fun o => by change (twistScalar ℂ r (J (A (.inl o)).1))⁻¹=1; dsimp only [J]; simp [(tA _).2,ordinary])
    (fun i => by change (twistScalar ℂ r (J (A (.inr i)).1))⁻¹^2=1; dsimp only [J]; rw [(tA _).2,signed]; norm_num)
    f (fun g i => ⟨(block g i).1,(block g i).2.1⟩)
    (fun g o => by
      obtain ⟨_,_,h10,h11⟩ := block g (.inl o)
      change S (J (B g).1) (A (.inl o)).1= f g (.inl o) ∧ S (J (B g).1) (J (A (.inl o)).1)= -f g (.inl o)
      dsimp only [S,J]; rw [h10,h11,ordinary]; simp [f])
    (fun g i => by
      obtain ⟨_,_,h10,h11⟩ := block g (.inr i)
      change S (J (B g).1) (A (.inr i)).1= -f g (.inr i) ∧ S (J (B g).1) (J (A (.inr i)).1)=f g (.inr i)
      dsimp only [S,J]; rw [h10,h11,signed]; simp [f])
    ξ η unit move
  change (∑ i,wt (.inr i))+2*(∑ o,wt (.inl o))≤_ ∧ (∑ i,wt (.inr i))≤_ ∧ (∑ o,wt (.inl o))≤_
  change (∑ i,‖z (.inr i)‖^2)+2*(∑ o,‖z (.inl o)‖^2)≤_ ∧
    4*(∑ i,‖z (.inr i)‖^2)≤_ ∧ 4*(∑ o,‖z (.inl o)‖^2)≤_ at bounds
  simp only [weights,←Finset.mul_sum]
  constructor
  · rw [mul_div_assoc]; linarith only [bounds.1]
  · exact bounds.2

end CatLib.FusionCenter.NegativeCentralInvolution
