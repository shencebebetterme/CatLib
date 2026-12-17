/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Pivotal.PointedSpherical
public import CatLib.Classification.RankTwo.Center.InductionCenter
public import CatLib.FusionCategory.Center.Semisimplicity
public import CatLib.FusionCategory.Center.Finiteness
public import CatLib.FusionCategory.Center.FiniteLength
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Center.Colimits
public import CatLib.FusionCategory.Center.Limits
public import CatLib.FusionCategory.Center.Linear
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.FusionCategory.Center.Trace
public import CatLib.FusionRing.Table.Subrings

/-! # The two simple lifts of the rank-two generator in the Drinfeld center

When the center is fusion and the coefficient is positive, the four restriction
columns force each of the last two central simples to be self-dual. Each one
generates a copy of the rank-two fusion table. This is Ostrik's Lemma 2.2.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.RankTwo

open CatLib CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private theorem column_table {t : FusionTable 4} {d : Fin 4 → Fin 4} {n : ℕ}
    (hn : 0 < n) (laws : t.Laws 0 d) (comm : ∀ i j k, t i j k = t j i k)
    (dual : ∀ i, i = 2 ∨ i = 3 → d i = 2 ∨ d i = 3)
    (res : ∀ i j, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      t i j 0 + t i j 1 = 1 ∧ n * t i j 1 + t i j 2 + t i j 3 = n) :
    d 2 = 2 ∧ d 3 = 3 ∧ t 2 2 1 = 0 ∧ t 2 2 3 = 0 ∧ t 2 2 2 = n ∧
      t 3 3 1 = 0 ∧ t 3 3 2 = 0 ∧ t 3 3 3 = n ∧ t 2 3 1 = 1 := by
  have h2 : (2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3 := Or.inl rfl
  have h3 : (3 : Fin 4) = 2 ∨ (3 : Fin 4) = 3 := Or.inr rfl
  have pair := laws.2.2.2.1
  have inv := laws.2.2.1
  have a := res 2 2 h2 h2
  have b := res 2 3 h2 h3
  have c := res 3 3 h3 h3
  have d2 : d 2 = 2 := by
    rcases dual 2 h2 with hd | hd
    · exact hd
    have dd : d 3 = 2 := hd ▸ inv 2
    have h22 : t 2 2 0 = 0 := by simp [pair, hd]
    have h33 : t 3 3 0 = 0 := by simp [pair, dd]
    have h23 : t 2 3 0 = 1 := by simp [pair, hd]
    have a1 : t 2 2 1 = 1 := by omega
    have c1 : t 3 3 1 = 1 := by omega
    have b1 : t 2 3 1 = 0 := by omega
    simp [a1] at a
    simp [c1] at c
    simp [b1] at b
    have x : t 2 3 2 = t 2 2 2 := (comm 2 3 2).trans (by simpa [dd] using laws.reciprocity 3 2 2)
    have y : t 2 3 3 = t 3 3 3 := by simpa [hd] using laws.reciprocity 2 3 3
    omega
  have d3 : d 3 = 3 := (dual 3 h3).resolve_left (fun h => (by decide : (3 : Fin 4) ≠ 2)
    ((show Function.Involutive d from inv).injective (h.trans d2.symm)))
  have h22 : t 2 2 0 = 1 := by simp [pair, d2]
  have h33 : t 3 3 0 = 1 := by simp [pair, d3]
  have h23 : t 2 3 0 = 0 := by simp [pair, d2]
  have a1 : t 2 2 1 = 0 := by omega
  have b1 : t 2 3 1 = 1 := by omega
  have c1 : t 3 3 1 = 0 := by omega
  simp [a1] at a
  simp [b1] at b
  simp [c1] at c
  have x : t 2 2 3 = t 2 3 2 := by simpa [d2] using laws.reciprocity 2 2 3
  have y : t 3 3 2 = t 2 3 3 := (by simpa [d3] using laws.reciprocity 3 3 2 : t 3 3 2 = t 3 2 3).trans (comm 3 2 3)
  exact ⟨d2, d3, a1, by omega, by omega, c1, by omega, by omega, b1⟩

/-- Label the four columns in the order unit, second induced-unit constituent,
first lift, second lift. -/
private theorem number_columns {I : Type*} [Fintype I] (u : I) (c : I → ℕ × ℕ) {n : ℕ} (hn : 0 < n)
    (hu : c u = (1, 0)) (hc : Finset.univ.val.map c = {(1,0), (1,n), (0,1), (0,1)}) :
    ∃ e : Fin 4 ≃ I, e 0 = u ∧ ∀ i, c (e i) = ![(1,0), (1,n), (0,1), (0,1)] i := by
  classical
  obtain ⟨a, ha, ca, h₁⟩ := (Multiset.map_eq_cons ..).mpr hc
  obtain ⟨b, hb, cb, h₂⟩ := (Multiset.map_eq_cons ..).mpr h₁
  obtain ⟨v, hv, cv, h₃⟩ := (Multiset.map_eq_cons ..).mpr h₂
  obtain ⟨w, hw, cw, h₄⟩ := (Multiset.map_eq_cons ..).mpr h₃
  have rest := Multiset.map_eq_zero.mp h₄
  have full : (Finset.univ : Finset I).val = a ::ₘ b ::ₘ v ::ₘ w ::ₘ 0 := by
    rw [← Multiset.cons_erase ha, ← Multiset.cons_erase hb, ← Multiset.cons_erase hv, ← Multiset.cons_erase hw, rest]
  let f : Fin 4 → I := ![a,b,v,w]
  have nd := (Finset.univ : Finset I).nodup
  rw [full] at nd
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, Multiset.nodup_zero,
    not_or, and_true, or_false] at nd
  have sur (x : I) : x = a ∨ x = b ∨ x = v ∨ x = w := by
    have h : x ∈ (Finset.univ : Finset I).val := Finset.mem_univ x
    simpa [full] using h
  let e : Fin 4 ≃ I := Equiv.ofBijective f ⟨by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm], by
    intro x
    rcases sur x with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩⟩
  have hu' : u = a := by
    rcases sur u with h | h | h | h
    · exact h
    all_goals subst u; simp_all
  exact ⟨e, hu'.symm, fun i => by fin_cases i <;> first | exact ca | exact cb | exact cv | exact cw⟩


variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

attribute [local instance] centerRigid

/-- One of the two lifts of X, together with the central unit, is closed under
tensor products and lifts the full simple basis of the original category. -/
theorem Presentation.center_section_data (P : Presentation ℂ C)
    (hr : Fintype.card (SimpleClass C) = 2) (hn : 0 < P.n) [IsFusionCategory ℂ (Center C)] :
    ∃ σ : SimpleClass C ↪ SimpleClass (Center C),
      (∀ i, Nonempty ((σ i).rep.1 ≅ i.rep)) ∧ σ (fusionUnitClass ℂ) = fusionUnitClass ℂ ∧
      ∀ i j z, z ∉ Set.range σ →
        Module.finrank ℂ (z.rep ⟶ (σ i).rep ⊗ (σ j).rep) = 0 := by
  letI := FusionCategory.ofExisting ℂ (Center C)
  let : Finite (SimpleClass (Center C)) := finite_center_simples (C := C) ℂ
  let := Fintype.ofFinite (SimpleClass (Center C))
  let F := Center.forget C
  let a := (inductionAdjunction (C := C) ℂ).2
  let u := fusionUnitClass (C := C) ℂ
  let c := P.column F
  obtain ⟨e, eu, ec⟩ := number_columns (fusionUnitClass ℂ) c hn (P.unit_column F)
    (P.restriction_columns F a (fun i => ⟨P.underlyingInductionIso ℂ a i.rep⟩))
  let t := categoryTable ℂ e
  let d (i : Fin 4) := e.symm (fusionDualClass ℂ (e i))
  have laws : t.Laws 0 d := by simpa only [← eu, Equiv.symm_apply_apply] using categoryTable_laws ℂ e
  have comm (i j l) : t i j l = t j i l :=
    (Linear.homCongr ℂ (Iso.refl (e l).rep) (β_ (e i).rep (e j).rep)).finrank_eq
  have ce (i : Fin 4) (hi : i = 2 ∨ i = 3) : c (e i) = (0,1) := by
    rcases hi with rfl | rfl <;> exact ec _
  have lifts (i : Fin 4) (hi : i = 2 ∨ i = 3) : Nonempty ((e i).rep.1 ≅ P.x.rep) := by
    apply iso_of_simple_multiplicities ℂ
    intro l
    rcases P.labels l with rfl | rfl
    · rw [ite_eq_right P.ne_unit.symm]
      exact congrArg Prod.fst (ce i hi)
    · rw [ite_eq_left rfl]
      exact congrArg Prod.snd (ce i hi)
  have dual (i : Fin 4) (hi : i = 2 ∨ i = 3) : d i = 2 ∨ d i = 3 := by
    let b := e i
    let := simple_rightDual ℂ b.rep
    let δb : (fusionDualClass ℂ b).rep ≅ (b.repᘁ : Center C) := SimpleClass.repOfIso _
    let g : (fusionDualClass ℂ b).rep.1 ≅ P.x.rep := F.mapIso δb ≪≫
      (dualIso (lifts i hi).some).symm ≪≫ (object_selfDual ℂ hr P.x.rep).some.symm
    have H : (c (e (d i))).1 = 0 := by
      change Module.finrank ℂ (u.rep ⟶ (e (d i)).rep.1) = 0
      rw [show e (d i) = fusionDualClass ℂ b from e.apply_symm_apply _]
      exact (Linear.homCongr ℂ (Iso.refl u.rep) g).finrank_eq.trans (by
        simp [u, simpleClass_hom_finrank, P.ne_unit.symm])
    rw [ec] at H
    generalize d i = k at H ⊢
    fin_cases k <;> simp_all
  have sq := (P.coordinates (P.x.rep ⊗ P.x.rep)).symm
  rw [GrothendieckRing.of_tensor, ← P.generator, ← map_mul, RingEquiv.symm_apply_apply,
    QuadraticAlgebra.omega_mul_omega_eq_mk] at sq
  have hu : Module.finrank ℂ (u.rep ⟶ P.x.rep ⊗ P.x.rep) = 1 := by
    have hh : (Module.finrank ℂ (u.rep ⟶ P.x.rep ⊗ P.x.rep) : ℤ) = 1 := congrArg QuadraticAlgebra.re sq
    exact_mod_cast hh
  have hx : Module.finrank ℂ (P.x.rep ⟶ P.x.rep ⊗ P.x.rep) = P.n := by
    have hh : (Module.finrank ℂ (P.x.rep ⟶ P.x.rep ⊗ P.x.rep) : ℤ) = P.n := congrArg QuadraticAlgebra.im sq
    exact_mod_cast hh
  have res (i j : Fin 4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
      t i j 0 + t i j 1 = 1 ∧ P.n * t i j 1 + t i j 2 + t i j 3 = P.n := by
    let Y := (e i).rep ⊗ (e j).rep
    let g : F.obj Y ≅ P.x.rep ⊗ P.x.rep := (lifts i hi).some ⊗ᵢ (lifts j hj).some
    have mul (l : SimpleClass C) :
        Module.finrank ℂ (l.rep ⟶ P.x.rep ⊗ P.x.rep) =
          ∑ k, t i j k * restrictionCoeff ℂ F l (e k) :=
      (Linear.homCongr ℂ (Iso.refl l.rep) g).finrank_eq.symm.trans
        ((hom_finrank_image ℂ F l.rep Y).trans (Equiv.sum_comp e _).symm)
    have h₀ : 1 = ∑ k, t i j k * (c (e k)).1 := hu.symm.trans (mul u)
    have h₁ : P.n = ∑ k, t i j k * (c (e k)).2 := hx.symm.trans (mul P.x)
    simp only [Fin.sum_univ_four, ec] at h₀ h₁
    exact ⟨by simpa using h₀.symm, by simpa [Nat.mul_comm] using h₁.symm⟩
  obtain ⟨_, _, hA, hC, _⟩ := column_table hn laws comm dual res
  let σ : SimpleClass C ↪ SimpleClass (Center C) := {
    toFun := fun i => if i = u then e 0 else e 2
    inj' := by
      intro i j h
      rcases P.labels i with rfl | rfl <;> rcases P.labels j with rfl | rfl
      · rfl
      · simp [u, P.ne_unit] at h
      · simp [u, P.ne_unit] at h
      · rfl }
  have σu : σ u = e 0 := by simp [σ]
  have σx : σ P.x = e 2 := by simp [σ, u, P.ne_unit]
  refine ⟨σ, ?_, σu.trans eu, ?_⟩
  · intro i
    rcases P.labels i with rfl | rfl
    · rw [show σ (fusionUnitClass ℂ) = fusionUnitClass ℂ from σu.trans eu]
      exact ⟨F.mapIso (fusionUnitClassRepIso ℂ) ≪≫ (fusionUnitClassRepIso ℂ).symm⟩
    · rw [σx]; exact lifts _ (Or.inl rfl)
  · intro i j z hz
    obtain ⟨k, rfl⟩ := e.surjective z
    have hk0 : k ≠ 0 := fun hk => hz ⟨u, hk ▸ σu⟩
    have hk2 : k ≠ 2 := fun hk => hz ⟨P.x, hk ▸ σx⟩
    have other : k = 1 ∨ k = 3 := by omega
    have right (l : Fin 4) (hl : l = 0 ∨ l = 2) : t 0 l k = 0 := by
      rw [laws.1]; rcases hl with rfl | rfl <;> simp [hk0.symm, hk2.symm]
    have uu : σ (fusionUnitClass ℂ) = e 0 := σu
    rcases P.labels i with rfl | rfl <;> rcases P.labels j with rfl | rfl
    · rw [uu]; exact right _ (Or.inl rfl)
    · rw [uu, σx]; exact right _ (Or.inr rfl)
    · rw [uu, σx]; exact (comm 2 0 k).trans (right _ (Or.inr rfl))
    · rw [σx]; rcases other with rfl | rfl <;> assumption


end CatLib.RankTwo
