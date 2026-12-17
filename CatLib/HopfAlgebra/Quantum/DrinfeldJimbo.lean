/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:57:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Antipode

/-! # The quantum group of a symmetrizable Cartan matrix (EGNO 5.7.2)

The Chevalley involution exchanges E and F and inverts the torus.
Composing it with S gives a second involution, so S is bijective for
every datum. The values on E, F and K determine the Hopf structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
open HopfAlgebra
open scoped TensorProduct

/-- Exchange the two halves and invert the toral generators. -/
def reflect : Generator ι → Generator ι
  | .E i => .F i
  | .F i => .E i
  | .K i => .Kinv i
  | .Kinv i => .K i

theorem chevalley_relations : Relations D (gen D ∘ reflect) where
  inv_right := Kinv_mul_K D
  inv_left := K_mul_Kinv D
  torus := torus_inv D
  pos := Kinv_mul_F D
  neg := Kinv_mul_E D
  comm i := by
    change F D i * E D i - E D i * F D i = D.coeff i • (Kinv D i - K D i)
    rw [← neg_sub, commutator, ← smul_neg (D.coeff i) (K D i - Kinv D i), neg_sub]
  cross _ _ h := (E_mul_F D h.symm).symm
  serreE _ _ h := serre_F D h
  serreF _ _ h := serre_E D h

/-- The Chevalley involution. -/
def chevalley : U D →ₐ[k] U D := lift D _ (chevalley_relations D)

@[simp] theorem chevalley_gen (a : Generator ι) :
    chevalley D (gen D a) = gen D (reflect a) := lift_gen _ _ _ _

theorem chevalley_involutive : Function.Involutive (chevalley D) := by
  have h : (chevalley D).comp (chevalley D) = AlgHom.id k (U D) := by
    apply hom_ext D
    intro a
    cases a <;> simp [reflect]
  exact fun x => DFunLike.congr_fun h x

theorem chevalley_antipode_involutive :
    Function.Involutive (fun x : U D => chevalley D (antipode k x)) := by
  intro z
  change chevalley D (antipode k (chevalley D (antipode k z))) = z
  induction ((adjoin_range_gen D).ge ⟨⟩ : z ∈ Algebra.adjoin k (Set.range (gen D)))
      using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    cases a <;> simp only [antipode_gen, antipodeValue, map_neg, map_mul, E, F, K, Kinv,
      chevalley_gen, reflect, antipode_mul_antidistrib]
    · rename_i i
      change -(K D i * -(Kinv D i * E D i)) = E D i
      rw [mul_neg (K D i) (Kinv D i * E D i), neg_neg, ← mul_assoc, K_mul_Kinv, one_mul]
    · rename_i i
      change -(-(F D i * K D i) * Kinv D i) = F D i
      rw [neg_mul (F D i * K D i) (Kinv D i), neg_neg, mul_assoc, K_mul_Kinv, mul_one]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, map_smul, map_one,
      map_smul, antipode_one, map_smul, map_one]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | mul a b _ _ ha hb => simp only [antipode_mul_antidistrib, map_mul, ha, hb]

/-- EGNO requires a bijective antipode in addition to the two convolution laws. -/
theorem hasBijectiveAntipode : HasBijectiveAntipode k (U D) := by
  have h := chevalley_antipode_involutive D
  refine ⟨fun _ _ e => h.injective (congrArg (chevalley D) e), ?_⟩
  intro y
  obtain ⟨x,hx⟩ := h.surjective (chevalley D y)
  exact ⟨x,(chevalley_involutive D).injective hx⟩

/-- An algebra map is already determined by E, F, K. -/
theorem hom_ext_EFK {B : Type*} [Semiring B] [Algebra k B] {a b : U D →ₐ[k] B}
    (hE : ∀ i, a (E D i) = b (E D i)) (hF : ∀ i, a (F D i) = b (F D i))
    (hK : ∀ i, a (K D i) = b (K D i)) : a = b := by
  apply hom_ext D
  rintro (i | i | i | i)
  · exact hE i
  · exact hF i
  · exact hK i
  · change a (Kinv D i) = b (Kinv D i)
    exact left_inv_eq_right_inv (a := b (K D i))
      (by rw [← hK, ← map_mul, Kinv_mul_K, map_one])
      (by rw [← map_mul, K_mul_Kinv, map_one])

/-- Uniqueness of the three maps in EGNO Theorem 5.7.2, with precisely
the given prescriptions and no extra hypotheses on Kᵢ⁻¹. -/
theorem unique (Δ : U D →ₐ[k] U D ⊗[k] U D) (ε : U D →ₐ[k] k)
    (S : U D →ₐ[k] (U D)ᵐᵒᵖ)
    (hΔE : ∀ i, Δ (E D i) = E D i ⊗ₜ[k] K D i + 1 ⊗ₜ[k] E D i)
    (hΔF : ∀ i, Δ (F D i) = F D i ⊗ₜ[k] 1 + Kinv D i ⊗ₜ[k] F D i)
    (hΔK : ∀ i, Δ (K D i) = K D i ⊗ₜ[k] K D i)
    (hεE : ∀ i, ε (E D i) = 0) (hεF : ∀ i, ε (F D i) = 0) (hεK : ∀ i, ε (K D i) = 1)
    (hSE : ∀ i, S (E D i) = MulOpposite.op (-(E D i * Kinv D i)))
    (hSF : ∀ i, S (F D i) = MulOpposite.op (-(K D i * F D i)))
    (hSK : ∀ i, S (K D i) = MulOpposite.op (Kinv D i)) :
    Δ = coproduct D ∧ ε = augmentation D ∧ S = antiHom D := by
  refine ⟨hom_ext_EFK D ?_ ?_ ?_, hom_ext_EFK D ?_ ?_ ?_, hom_ext_EFK D ?_ ?_ ?_⟩
  · exact fun i => (hΔE i).trans (coproduct_gen D (.E i)).symm
  · exact fun i => (hΔF i).trans (coproduct_gen D (.F i)).symm
  · exact fun i => (hΔK i).trans (coproduct_gen D (.K i)).symm
  · exact fun i => (hεE i).trans (augmentation_gen D (.E i)).symm
  · exact fun i => (hεF i).trans (augmentation_gen D (.F i)).symm
  · exact fun i => (hεK i).trans (augmentation_gen D (.K i)).symm
  · exact fun i => (hSE i).trans (antiHom_gen D (.E i)).symm
  · exact fun i => (hSF i).trans (antiHom_gen D (.F i)).symm
  · exact fun i => (hSK i).trans (antiHom_gen D (.K i)).symm

end CatLib.QuantumGroup
