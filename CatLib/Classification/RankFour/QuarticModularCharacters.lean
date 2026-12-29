/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticConductor
public import CatLib.NumberTheory.RealCyclotomicQuotient
public import CatLib.Classification.RankFour.QuarticFourierCharacters
public import CatLib.FusionCategory.Sphericalization.ConductorEstimates

/-! # The signed conductor estimate on an actual quartic orbit

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory MonoidalCategory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open CatLib.FusionCenter CatLib.InducedUnit CatLib.CharacterProjector CatLib.RankFour.QuarticDescent
open scoped Classical
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) {v w : ℝ}
  (A : QuarticReciprocalOrbit (fusionGlobalFPDim (C:=C) ℂ) (signedSquaredDimension sd)
    (signedDimensionField sd) v w)

private theorem automorphisms_agree (σ τ : ℂ ≃ₐ[ℚ] ℂ) (eq : A.ρ σ=A.ρ τ)
    {z : ℂ} (hz : z∈signedDimensionField sd) : σ z=τ z := by
  have h := A.move σ 0 ⟨z,hz⟩
  rw [eq,A.move τ 0 ⟨z,hz⟩,A.idτ] at h
  exact h.symm

/-- A transitive abelian action is regular on its orbit. -/
private def orbitLabels : A.ρ.range ≃ Fin 4 :=
  Equiv.ofBijective (fun g => g.val 0) ⟨by
    rintro ⟨_,σ,rfl⟩ ⟨_,τ,rfl⟩ eq
    apply Subtype.ext
    apply Equiv.ext; intro i
    obtain ⟨l,hl⟩ := A.transitive 0 i
    have a := congrArg (fun f : Equiv.Perm (Fin 4) => f 0) (A.comm σ l).eq
    have b := congrArg (fun f : Equiv.Perm (Fin 4) => f 0) (A.comm τ l).eq
    change A.ρ σ (A.ρ l 0) = A.ρ l (A.ρ σ 0) at a
    change A.ρ τ (A.ρ l 0) = A.ρ l (A.ρ τ 0) at b
    change A.ρ σ 0=A.ρ τ 0 at eq
    rw [hl,eq] at a; rw [hl] at b
    exact a.trans b.symm,
    fun i => by obtain ⟨σ,eq⟩ := A.transitive 0 i; exact ⟨⟨A.ρ σ,σ,rfl⟩,eq⟩⟩

variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]

/-- On a real quartic cyclotomic quotient, Lemma 3.6 supplies the signed
estimate for the reciprocal spectrum. The three characters, their orders,
all four signed columns, and their common Fourier norm are constructed. -/
theorem quartic_estimate_of_center_congruence {N : ℕ} [NeZero N]
    (Q : CenterCongruenceAction sd N) (φ : (ZMod N)ˣ →* A.ρ.range)
    (surj : Function.Surjective φ) (real : φ (-1)=1)
    (action : ∀ u,(φ u).val=A.ρ (Q.conjugation u).toRatAlgEquiv) :
    Nonempty (QuarticSignedConductorEstimate A.q) := by
  classical
  let H := A.ρ.range
  let l := orbitLabels sd A
  let : Fintype H := Fintype.ofEquiv (Fin 4) l.symm
  let lift (g : H) := Classical.choose g.property
  have image (g : H) : A.ρ (lift g)=g.val := Classical.choose_spec g.property
  have degree : Nat.card H=4 := (Nat.card_congr l).trans (by simp)
  obtain ⟨F⟩ := quartic_quotient_characters φ surj real degree
  have l0 : l 1=0 := rfl
  let E := signedSquaredDimension sd
  let p := coverPivotal sd
  have emem : E∈signedDimensionField sd :=
    (signedDimensionField sd).sum_mem fun i _ =>
      (signedDimensionField sd).pow_mem (IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩) 2
  have dm := perron_mem_signedDimensionField sd
  have shift (g : H) {z : ℂ} (hz : z∈signedDimensionField sd) :
      lift g z=A.τ (l g) z := by
    have h := A.move (lift g) 0 ⟨z,hz⟩
    rw [image,A.idτ] at h
    exact h.symm
  have distinct := conjugate_pivotal_character_injective sd (fun g : H => (lift g).toRingEquiv) (by
    intro g h eq
    have val := DFunLike.congr_fun eq ⟨_,dm⟩
    change lift g (fusionGlobalFPDim (C:=C) ℂ : ℂ)=lift h (fusionGlobalFPDim (C:=C) ℂ : ℂ) at val
    rw [shift g dm,shift h dm] at val
    exact l.injective (A.dist val))
  let a : H := ⟨A.ρ A.γ,A.γ,rfl⟩
  let signed (h : H) := (lift (h*a)).toRingHom.comp (pivotalCharacter p)
  let cols : Empty ⊕ H → GrothendieckRing (Cover sd) →+* ℂ := Sum.elim Empty.elim signed
  have inj : Function.Injective cols := by
    intro x y eq
    cases x with
    | inl x => exact x.elim
    | inr x =>
      cases y with
      | inl y => exact y.elim
      | inr y => exact congrArg Sum.inr (mul_right_cancel (distinct eq))
  have allSigned (h : H) : cols (.inr h) (GrothendieckRing.of (signObject sd))= -1 := by
    simp [cols,signed,p,pivotalCharacter_of,signObject_dimension]
  have code (h : H) : codegree (cols (.inr h)) / 2 = lift (h*a) E := by
    have dim : codegree (pivotalCharacter p) = 2*E := by
      simpa only [codegree,pivotalCharacter_of,p,E] using cover_dimension_eq_twice sd
    have eq : codegree (cols (.inr h)) = lift (h*a) (codegree (pivotalCharacter p)) := by
      simp [codegree,cols,signed]
    rw [eq,dim,map_mul,map_ofNat]; ring
  have entry (g h : H) : (lift g (codegree (cols (.inr h)) / 2))⁻¹=(A.q (l (g*h)):ℂ) := by
    rw [code]
    have cmp : lift g (lift (h*a) E) = lift (g*h) (A.γ E) := by
      apply automorphisms_agree sd A ((lift g)*(lift (h*a))) ((lift (g*h))*A.γ) _ emem
      simp only [map_mul,image,Subgroup.coe_mul,a,mul_assoc]
    rw [cmp,shift _ A.signed_mem,A.signed,inv_inv]
  let π := F.label.trans l
  refine ⟨⟨π,by simpa [π,F.zero] using l0,F.cyclic,N,inferInstance,F.character,F.even,F.nontrivial,F.faithful,?_⟩⟩
  intro j
  have orbit (u : (ZMod N)ˣ) : ∃ π : Equiv.Perm H,
      (∀ g, F.weight j g = F.character j u * F.weight j (π g)) ∧
      ∀ g (W : SimpleClass (Center (Cover sd))),
        Q.conjugation u (lift g (pivotalDimension ℂ p W.rep.1 /
          ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep ^ 2)) =
        lift (π g) (pivotalDimension ℂ p W.rep.1 /
          ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep ^ 2) := by
    refine ⟨Equiv.mulLeft (φ u),F.transform j u,fun g W => ?_⟩
    apply automorphisms_agree sd A ((Q.conjugation u).toRatAlgEquiv*(lift g)) (lift (φ u*g)) _ (normalized_vacuum_mem sd W)
    rw [map_mul,image,image,Subgroup.coe_mul,action]
  have est := (ordinary_signed_conductor_bounds sd Q (fun g : H => (lift g).toRingEquiv)
    distinct cols inj (fun o => o.elim) allSigned (F.character j) (F.weight j) (F.unit j) orbit).2
  let q := fun g : H => A.q (l g)
  let total := ∑ g : H, F.weight j g * (q g:ℂ)
  have same (h : H) : ‖∑ g : H,F.weight j g * (q (g*h):ℂ)‖=‖total‖ := by
    calc
      _ = ‖(∑ g : H,F.weight j g * (q (g*h):ℂ)) * F.weight j h‖ := by rw [norm_mul,F.unit, mul_one]
      _ = _ := by
        rw [Finset.sum_mul]
        have eq (g : H) : F.weight j g * (q (g*h):ℂ) * F.weight j h =
            F.weight j (g*h) * (q (g*h):ℂ) := by rw [map_mul]; ring
        simp_rw [eq]
        exact congrArg norm (Equiv.sum_comp (Equiv.mulRight h) (fun g => F.weight j g * (q g:ℂ)))
  change (∑ h : H, ‖∑ g : H,F.weight j g * (lift g (codegree (cols (.inr h))/2))⁻¹‖^2) ≤ _ at est
  simp_rw [entry,show ∀ g : H, A.q (l g)=q g from fun _ => rfl,same] at est
  have card : Fintype.card H=4 := (Nat.card_eq_fintype_card (α:=H)).symm.trans degree
  simp [card] at est
  change fourierSquares F.cyclic (q ∘ F.label) j ≤ _
  rw [F.fourier]
  linarith

/-- If the congruence action has level `N` and its diagonal automorphisms
act by the cyclotomic powers at that level, the quartic Fourier estimate
requires only membership of the Perron dimension in that cyclotomic field. -/
theorem quartic_estimate_of_cyclotomic_congruence {N : ℕ} [NeZero N]
    (Q : CenterCongruenceAction sd N) (ζ : ℂ) (prim : IsPrimitiveRoot ζ N)
    (power : ∀ u : (ZMod N)ˣ, Q.conjugation u ζ=ζ^(u:ZMod N).val)
    (mem : (fusionGlobalFPDim (C:=C) ℂ:ℂ)∈IntermediateField.adjoin ℚ {ζ}) :
    Nonempty (QuarticSignedConductorEstimate A.q) := by
  have detect (f g : ℂ ≃ₐ[ℚ] ℂ) (eq : f (fusionGlobalFPDim (C:=C) ℂ:ℂ)=g (fusionGlobalFPDim (C:=C) ℂ:ℂ)) :
      A.ρ f=A.ρ g := by
    let z : signedDimensionField sd := ⟨_,perron_mem_signedDimensionField sd⟩
    let l := orbitLabels sd A
    have h : A.τ (A.ρ f 0) z=A.τ (A.ρ g 0) z := by rw [A.move,A.move,A.idτ]; exact eq
    have same := A.dist h
    exact congrArg Subtype.val (l.injective (show l ⟨A.ρ f,f,rfl⟩=l ⟨A.ρ g,g,rfl⟩ from same))
  obtain ⟨φ,onto,real,act⟩ := quotient_of_real_cyclotomic_generator prim _ mem
    (fun u => (Q.conjugation u).toRatAlgEquiv) power A.ρ detect
  exact quartic_estimate_of_center_congruence sd A Q φ onto real act

end CatLib.RankFour
