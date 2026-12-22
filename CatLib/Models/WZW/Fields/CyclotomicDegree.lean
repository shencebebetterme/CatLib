/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:30:48 +08:00
-/
module

public import CatLib.Models.WZW.Fields.RealStabilizer
public import CatLib.NumberTheory.RealCyclotomicIntersection

/-! # Degrees of cyclotomic subfields from the powers fixing them -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

open SlTwo (realField)
variable {m : ℕ}

theorem cyclotomic_degree (hm : 0 < m) : Module.finrank ℚ (cyclotomic m) = m.totient := by
  let : NeZero m := ⟨hm.ne'⟩
  have h := indicatorValueField_degree hm
  rw [indicatorValueField_eq_adjoin_root (show IsPrimitiveRoot (zeta m) m from
    Complex.isPrimitiveRoot_exp _ hm.ne')] at h
  exact h

theorem subfield_degree (hm : 0 < m) {K : IntermediateField ℚ ℂ} (sub : K ≤ cyclotomic m)
    (s : Finset (Fin m)) (hs : ∀ i ∈ s, i.val.Coprime m)
    (h : ∀ (σ : ℂ ≃+* ℂ) (i : Fin m), i.val.Coprime m → σ (zeta m) = zeta m ^ i.val →
      (FixesField K σ ↔ i ∈ s)) :
    Module.finrank ℚ K * s.card = m.totient := by
  let : NeZero m := ⟨hm.ne'⟩
  let J := cyclotomic m
  let B := IntermediateField.restrict sub
  have p : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  have hz : zeta m ∈ J := mem_adjoin_simple_self ℚ _
  let z : J := ⟨zeta m,hz⟩
  let : FiniteDimensional ℚ J := FiniteDimensional.of_finrank_pos
    (show 0 < Module.finrank ℚ (cyclotomic m) by rw [cyclotomic_degree hm]; exact Nat.totient_pos.mpr hm)
  let : IsCyclotomicExtension {m} ℚ J :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ ℂ J p).mpr rfl
  let : IsGalois ℚ J := IsCyclotomicExtension.isGalois {m} ℚ J
  have realize (i : s) : ∃ f : B.fixingSubgroup, (f.val z : ℂ) = zeta m ^ i.val.val := by
    obtain ⟨σ,g⟩ := CyclotomicProjection.power_automorphism hm (hs _ i.property).symm
    have e : σ.toRingEquiv (zeta m) = zeta m ^ i.val.val := g _ p.pow_eq_one
    have fix := (h σ.toRingEquiv i (hs _ i.property) e).mpr i.property
    have a : σ.restrictNormal J ∈ B.fixingSubgroup := by
      refine (B.mem_fixingSubgroup_iff _).mpr fun x hx => Subtype.ext ?_
      exact (AlgEquiv.restrictNormal_commutes σ J x).trans (fix _ ((mem_restrict sub x).mp hx))
    exact ⟨⟨_,a⟩,(AlgEquiv.restrictNormal_commutes σ J z).trans e⟩
  choose f hf using realize
  have inj : Function.Injective f := by
    intro a b eq
    have t := hf a
    rw [eq,hf] at t
    exact Subtype.ext (Fin.ext (p.pow_inj a.val.isLt b.val.isLt t.symm))
  have sur : Function.Surjective f := by
    intro u
    obtain ⟨σ,hσ⟩ := extend_complex_embedding J (J.val.comp u.val.toAlgHom)
    obtain ⟨i,c,g⟩ := power_exists hm σ.toRingEquiv
    have hi : i ∈ s := by
      refine (h _ _ c g).mp ?_
      intro x hx
      let y : J := ⟨x,sub hx⟩
      have e := (B.mem_fixingSubgroup_iff _).mp u.property y ((mem_restrict sub y).mpr hx)
      exact (hσ y).trans (congrArg Subtype.val e)
    let a : s := ⟨i,hi⟩
    refine ⟨a,Subtype.ext (AlgEquiv.ext fun x => Subtype.ext ?_)⟩
    obtain ⟨τ,hτ⟩ := extend_complex_embedding J (J.val.comp (f a).val.toAlgHom)
    have e : τ.toRingEquiv (zeta m) = σ.toRingEquiv (zeta m) :=
      (hτ z).trans ((hf a).trans g.symm)
    exact (hτ x).symm.trans ((cyclotomic_agree _ _ e x.property).trans (hσ x))
  have n := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,IsGalois.card_fixingSubgroup_eq_finrank] at n
  have r := Module.finrank_mul_finrank ℚ B J
  rw [← (restrictAlgEquiv sub).toLinearEquiv.finrank_eq,← n] at r
  exact r.trans (cyclotomic_degree hm)

theorem real_degree (hm : 2 < m) : Module.finrank ℚ (realField m) * 2 = m.totient := by
  let a : Fin m := ⟨1,by omega⟩
  let b : Fin m := ⟨m-1,by omega⟩
  have ne : a ≠ b := fun e => by have : 1 = m-1 := congrArg Fin.val e; omega
  have eq : ({a,b} : Finset (Fin m)).card = 2 := by simp [ne]
  rw [← eq]
  apply subfield_degree (by omega) (real_le_cyclotomic m)
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact Nat.coprime_one_left _
    exact Nat.coprime_self_sub_left (by omega) |>.mpr (Nat.coprime_one_left _)
  intro σ i _ e
  rw [fixes_real_iff (by omega) (by omega) (dvd_refl m) σ e,Nat.mod_eq_of_lt i.isLt]
  simp only [mem_insert,mem_singleton,Fin.ext_iff,a,b]
  omega

end CatLib.WZW
