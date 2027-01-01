/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:15:47 +08:00
-/
import integrations.gln.SplitTrace

/-! # Inverting the induced action on the cocycle summand -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands
open ProductFormulaTraceTheory UniversalCocycleFamily GaussianElimination
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {J d : Type} [Fintype J] [Fintype d] [DecidableEq d]
    {I : Set Γ} {O Λ : Type} [CommRing O] [Algebra O (PadicAlgCl l)]
    [Ring Λ] [Algebra O Λ] {κ : Γ →* Λ} {ξ : J → Γ → Λ} {y : J → Γ}

private def adjusted (κ : Γ →* Λ) (ξ : J → Γ → Λ) (w : Γ) (u : Λ)
    (ψ : Γ →* Γ) (D : Λ) (j : J) (x : Γ) :=
  D * ξ j (ψ x) - (1 - κ x) * (u * (D * ξ j (ψ w)))

private theorem adjusted_eval (h : UniversalCocycleFamily.Fam l O κ I ξ y)
    (lc : IsLocallyConstant κ) (hi : ∀ g ∈ I, κ g = 1)
    (w : Γ) (u : Λ) (ψ : Γ →* Γ) (hc : Continuous ψ) (hI : ∀ g ∈ I, ψ g ∈ I)
    (D : Λ) (hD : ∀ g, D * κ (ψ g) = κ g * D)
    (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l)) (hinj : Function.Injective ρ)
    (j : J) (x : Γ) :
    (∑ k, ξ k x * reducedOperator κ ξ y w u ψ D k j) = adjusted κ ξ w u ψ D j x := by
  apply hinj
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : d → PadicAlgCl l := Pi.single i 1
  let Z := CocyclesVanishingOn (fun g => ρ (κ g)) I
  let b := ρ (u * (D * ξ j (ψ w))) *ᵥ v
  have a : (fun g => ρ (1 - κ g) *ᵥ b) ∈ Z :=
    ⟨(lc.comp fun c => ρ (1 - c) *ᵥ b).continuous,fun g hg => by simp [hi g hg],
      fun g k => by simp [sub_mulVec,mulVec_sub]⟩
  let R := CocycleTrace.op (κ := fun g => ρ (κ g)) ψ hc hI (ρ D)
    (fun q => by rw [← map_mul,hD,map_mul])
  have e : (fun g => ρ (adjusted κ ξ w u ψ D j g) *ᵥ v) ∈ Z := by
    have t := Z.sub_mem (R ⟨_,(h d ρ).1 j v⟩).property a
    change (fun g => ρ D *ᵥ (ρ (ξ j (ψ g)) *ᵥ v) - ρ (1 - κ g) *ᵥ b) ∈ Z at t
    simpa only [adjusted,b,map_sub,map_mul,sub_mulVec,mulVec_mulVec] using t
  rw [map_sum,Matrix.sum_mulVec]
  simp only [map_mul,← mulVec_mulVec]
  exact ((h d ρ).2 _ e x).symm

theorem reduced_mul (h : UniversalCocycleFamily.Fam l O κ I ξ y)
    (lc : IsLocallyConstant κ) (hi : ∀ g ∈ I, κ g = 1)
    (w : Γ) (u : Λ) (hu : u * (1 - κ w) = 1)
    (φ ψ : Γ →* Γ) (hc : Continuous ψ) (hI : ∀ g ∈ I, ψ g ∈ I)
    (B D : Λ) (hB : ∀ g, B * κ (φ g) = κ g * B) (hD : ∀ g, D * κ (ψ g) = κ g * D)
    (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l)) (hinj : Function.Injective ρ) :
    reducedOperator κ ξ y w u φ B * reducedOperator κ ξ y w u ψ D =
      reducedOperator κ ξ y w u (ψ.comp φ) (B*D) := by
  have t (x) : B * (1 - κ (φ x)) = (1 - κ x) * B := by
    rw [mul_sub,sub_mul,hB,one_mul,mul_one]
  have e := adjusted_eval h lc hi w u ψ hc hI D hD ρ hinj
  ext i j
  rw [mul_apply]
  change (∑ k, (B * ξ k (φ (y i)) - (1 - κ (y i)) * (u * (B * ξ k (φ w)))) *
    reducedOperator κ ξ y w u ψ D k j) = _
  simp only [sub_mul (B * _) _ _,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,e]
  have q (x) : B * adjusted κ ξ w u ψ D j (φ x) =
      B * (D * ξ j (ψ (φ x))) - (1 - κ x) * (B * (u * (D * ξ j (ψ w)))) := by
    unfold adjusted
    rw [mul_sub,← mul_assoc B (1 - _),t,mul_assoc]
  simp only [q,reducedOperator,of_apply,MonoidHom.comp_apply,mul_assoc,mul_sub]
  have z (x : Λ) : u * ((1 - κ w) * x) = x := by rw [← mul_assoc,hu,one_mul]
  rw [z]
  abel

structure GroupInverse {M : Type} [Semigroup M] (A B : M) : Prop where
  commute : A * B = B * A
  left : A * B * A = A
  right : B * A * B = B

theorem reduced_inverse (h : UniversalCocycleFamily.Fam l O κ I ξ y)
    (lc : IsLocallyConstant κ) (hi : ∀ g ∈ I, κ g = 1)
    (w : Γ) (u : Λ) (hu : u * (1 - κ w) = 1)
    (φ ψ : Γ →* Γ) (hc : Continuous φ) (hc' : Continuous ψ)
    (hI : ∀ g ∈ I, φ g ∈ I) (hI' : ∀ g ∈ I, ψ g ∈ I)
    (ep : ∀ g, ψ (φ g) = g) (eq : ∀ g, φ (ψ g) = g)
    (B D : Λ) (hB : ∀ g, B * κ (φ g) = κ g * B) (hD : ∀ g, D * κ (ψ g) = κ g * D)
    (bd : B * D = 1) (db : D * B = 1)
    (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l)) (hinj : Function.Injective ρ) :
    GroupInverse (reducedOperator κ ξ y w u φ B) (reducedOperator κ ξ y w u ψ D) := by
  have e := reduced_mul h lc hi w u hu φ ψ hc' hI' B D hB hD ρ hinj
  have f := reduced_mul h lc hi w u hu ψ φ hc hI D B hD hB ρ hinj
  rw [bd,show ψ.comp φ = MonoidHom.id _ from MonoidHom.ext ep] at e
  rw [db,show φ.comp ψ = MonoidHom.id _ from MonoidHom.ext eq] at f
  have h1 (g : Γ) : (1 : Λ) * κ (MonoidHom.id _ g) = κ g * 1 := by simp
  refine ⟨e.trans f.symm,?_,?_⟩
  · rw [e,reduced_mul h lc hi w u hu _ φ hc hI _ _ h1 hB ρ hinj,one_mul,MonoidHom.comp_id]
  · rw [f,reduced_mul h lc hi w u hu _ ψ hc' hI' _ _ h1 hD ρ hinj,one_mul,MonoidHom.comp_id]

theorem GroupInverse.blocks {A B : Matrix J J Λ} (h : GroupInverse A B)
    {R : Type} [CommRing R] (ρ : Λ →+* Matrix d d R) :
    GroupInverse (bm ρ A) (bm ρ B) := by
  constructor <;> simp only [← blockMatrix_mul₉,h.commute,h.right]
  rw [← h.commute,h.left]

open Lean in
run_cmd do
  for name in [``reduced_mul,``reduced_inverse,``GroupInverse.blocks] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
