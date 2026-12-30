/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:20:26 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Labels

/-! # Distinguishing the simple central labels -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Double
open Label CategoryTheory Bicharacter Lens FusionMultiplicity.Rules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]

theorem support_single (a : A) (b : Bool) :
    (crossing χ τ (.inl (a,b))).support = {grp a} := Set.image_singleton

theorem support_pair (p : {p : A × A // p.1 < p.2}) :
    (crossing χ τ (.inr (.inl p))).support = {grp p.val.1,grp p.val.2} := by
  change grp '' ({p.val.1,p.val.2} : Set A) = _
  rw [Set.image_insert_eq,Set.image_singleton]

theorem support_defect (q : Refinements χ) (b : Bool) :
    (crossing χ τ (.inr (.inr (q,b)))).support = {duality} := rfl

theorem label_injective : Function.Injective (label χ τ) := by
  intro u v h
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
  change (crossing χ τ u).central _ (hexagon χ τ u) ≅
    (crossing χ τ v).central _ (hexagon χ τ v) at e
  have eq := MonomialCrossing.support_eq e
  have mem (a : A) := Set.ext_iff.mp eq (grp a)
  have odd := Set.ext_iff.mp eq duality
  rcases u with ⟨a,b⟩|⟨⟨a,b⟩,ab⟩|⟨q,b⟩ <;>
    rcases v with ⟨x,y⟩|⟨⟨x,y⟩,xy⟩|⟨r,y⟩ <;>
    simp [support_single,support_pair,support_defect] at mem odd
  · subst x
    have t := MonomialCrossing.fixed_scalar e (u := ()) (a := grp a) (b := duality) (c := duality)
      ⟨_,rfl,rfl⟩ (by simp) rfl rfl
    have hb : b = y := signed_injective (inv_ne_zero (χ a a).ne_zero) t
    rw [hb]
  · exact (xy.ne (((mem x).mpr (.inl rfl)).trans ((mem y).mpr (.inr rfl)).symm)).elim
  · exact (ab.ne (((mem a).mp (.inl rfl)).trans ((mem b).mp (.inr rfl)).symm)).elim
  · have a' := (mem a).mp (.inl rfl)
    have b' := (mem b).mp (.inr rfl)
    change a < b at ab
    change x < y at xy
    rcases a' with rfl|rfl <;> rcases b' with h|h
    · exact (ab.ne h.symm).elim
    · subst y; rfl
    · subst x; exact (lt_asymm ab xy).elim
    · exact (ab.ne h.symm).elim
  · have qr : q = r := by
      refine Subtype.ext (funext fun a => Units.ext ?_)
      exact MonomialCrossing.fixed_scalar e (u := ()) (a := duality) (b := grp a) (c := duality)
        rfl (by simp) rfl rfl
    subst r
    have t := MonomialCrossing.fixed_scalar e (u := ()) (a := duality) (b := duality) (c := grp 0)
      rfl (by simp) rfl rfl
    change signed (square χ τ q) b / (q.val (-0) : ℂ) =
      signed (square χ τ q) y / (q.val (-0) : ℂ) at t
    simp only [neg_zero,q.property.zero,Units.val_one,div_one] at t
    have nz : square χ τ q ≠ 0 := by
      intro z
      have eqn := square_unit χ τ q
      simp [z] at eqn
    rw [signed_injective nz t]

end CatLib.TambaraYamagami.Double
