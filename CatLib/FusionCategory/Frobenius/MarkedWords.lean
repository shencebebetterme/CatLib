/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:23:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExtendingFrames

/-! # Computing a profinite word from its two interval operators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

def Displays (ρ : Representation ℂ (GroupOf r n) V)
    (p : (𝟙_ C ⟶ X) →ₗ[ℂ] V) (g : GroupOf r n) (u : X ⟶ X) : Prop :=
  ∀ y, ρ g (p y) = p (y ≫ u)

variable {p : (𝟙_ C ⟶ X) →ₗ[ℂ] V} {u v : X ⟶ X}

theorem Marked.displays (m : Marked ρ L p) (z : L.Acts i d u)
    (l : n-(i+d)=a) (k : n-i=b) :
    Displays ρ p ((ordered r n).t a b) u := m.read z l k

namespace Displays
omit [BraidedCategory C]

theorem one : Displays ρ p 1 (𝟙 X) := fun y => by rw [map_one,Module.End.one_apply,Category.comp_id]

theorem mul (e : Displays ρ p g u) (k : Displays ρ p h v) :
    Displays ρ p (g*h) (v ≫ u) := by
  intro y
  rw [map_mul,Module.End.mul_apply,k,e,Category.assoc]

theorem cancel (e : Displays ρ p g u) (k : Displays ρ p h (v ≫ u)) :
    Displays ρ p (g⁻¹*h) v := by
  intro y
  rw [map_mul,Module.End.mul_apply,k,← Category.assoc,← e,Representation.inv_self_apply]

theorem inv (e : Displays ρ p g u) (k : v ≫ u = 𝟙 _) :
    Displays ρ p g⁻¹ v := by
  simpa only [mul_one] using e.cancel (show Displays ρ p 1 (v ≫ u) by rw [k]; exact one)

theorem word (q : FreePair →* End X) (a : Displays ρ p g (q first).asHom)
    (b : Displays ρ p h (q second).asHom) (z : FreeGroup (Fin 2)) :
    Displays ρ p (evaluate g h (External.Companion.incl _ z)) (q (External.Companion.incl _ z)).asHom := by
  induction z using FreeGroup.induction_on with
  | one => rw [map_one,map_one,map_one,End.one_asHom]; exact one
  | of j =>
    fin_cases j
    · change Displays _ _ (evaluate g h first) (q first).asHom
      rwa [evaluate_first]
    change Displays _ _ (evaluate g h second) (q second).asHom
    rwa [evaluate_second]
  | mul z w e k => rw [map_mul,map_mul,map_mul,End.mul_asHom]; exact e.mul k
  | inv_of j e =>
    rw [map_inv,map_inv]
    exact e.inv (by rw [← End.mul_asHom,← map_mul,mul_inv_cancel,map_one,End.one_asHom])

theorem profinite [FiniteDimensional ℂ V] (c : PlaceContinuous κ.toRingHom ρ)
    {q : FreePair →* End X} (k : PlaceContinuous κ.toRingHom q)
    (a : Displays ρ p g (q first).asHom) (b : Displays ρ p h (q second).asHom)
    (z : FreePair) : Displays ρ p (evaluate g h z) (q z).asHom := by
  intro y
  exact ((c.comp (evaluate g h).continuous).map (LinearMap.applyₗ (p y))).dense_ext
    (((k.map End.linearEquiv.toLinearMap).map (Linear.leftComp ℂ _ y)).map p)
    (incl_dense _) (fun w => word q a b w y) z

end Displays
end Cable


end CatLib.Frobenius.Growth
