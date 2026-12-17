/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:16:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TurnAction
public import CatLib.FusionCategory.Frobenius.MotionTransport
public import CatLib.FusionCategory.Frobenius.CyclicPeriods

/-! # Rotation paths for arbitrary choices of disk ordering -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}



open Intervals Sphere
variable [Fintype I] [Fintype K] {w : Fin n → I}
    (r : ℕ) {l j k : ℕ} (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)
    (o : Order w (τ ∘ joined a b d e)) (o' : Order w (τ ∘ joined e a b d))
local notation "Q" => modelColors F E τ
local notation "π" => projection r (stabilizer w)


theorem turn_zero (n m l j : ℕ) :
    let N := n+m+l+j
    let γ := turning n m l j N
    sphereMap N (γ * loopZero n m l j) =
      sphereMap N (twist (strand N) (l+m) (n+j) * γ) := by
  intro N γ
  have h := cross_twist (strand_artin N) (n+m+l) j 0 (l+m) le_rfl (by omega)
  rw [Nat.add_zero] at h
  rw [zero_interval,h,map_mul,map_mul,sphere_complement (l+m) (n+j) (by omega)]

theorem turn_one (n m l j : ℕ) :
    let N := n+m+l+j
    let γ := turning n m l j N
    γ * loopOne n m l j = twist (strand N) l (m+n) * γ := by
  intro N γ
  rw [one_interval]
  exact cross_twist (strand_artin N) _ _ _ _ le_rfl (by omega)

theorem rotate_disks :
    ∃ g : stabilizer w,
      Four.Exchange (slice r τ a b d e o) (slice r τ e a b d o') (π g) 1 1 ∧
      ∀ x : 𝟙_ D ⟶ word F w, coordinates F E τ e a b d o' (x ≫ coloredMove F w g) =
        coordinates F E τ a b d e o x ≫ turnHom Q a b d e := by
  obtain ⟨f,hf,eq⟩ := turn_action Q a b d e
  obtain ⟨g,hg,H⟩ := hf.transport F E τ r o o'
  obtain ⟨h₀,h₁⟩ := (endpoints_iff r τ a b d e o _).mp (slice_endpoints r τ _ _ _ _ o)
  obtain ⟨h₂,h₃⟩ := (endpoints_iff r τ e a b d o' _).mp (slice_endpoints r τ _ _ _ _ o')
  refine ⟨g,⟨⟨one_pow _,one_pow _,Commute.one_left _,fun _ => Commute.one_right _,
    fun _ => Commute.one_right _⟩,?_,?_⟩,?_⟩
  · rw [h₀,h₃,mul_one]
    exact H (atZero a b d e) (atOne e a b d) (fun N => twist (strand N) (j+l) (m+k))
      (one_interval k m l j) (turn_zero m l j k)
  · rw [h₁,h₂,mul_one]
    exact H (atOne a b d e) (atZero e a b d) (fun N => twist (strand N) j (l+m))
      (zero_interval k m l j) (congrArg _ (turn_one m l j k))
  · intro x
    simp only [coordinates,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_inv,
      Category.id_comp,Iso.symm_hom]
    rw [hg]
    apply (cancel_mono (fourIso e a b d Q).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,← eq,Category.assoc,
      Iso.inv_hom_id_assoc]

end CatLib.Frobenius.Disk
