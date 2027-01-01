/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:48:28 +08:00
-/
import integrations.gln.SeriesTests

/-! # The central translation for varying spherical parameters

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/WhittakerUnfolding/TwoSides.lean.
The multiplier is common to all systems with the same determinant.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {ka K Om I : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
    {F : AdditiveCharacterFrame ka K Om} {w : I → Sat ka K Om}
    {Wh : I → Fam ka K (k+2) → Om}

theorem common_translate (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : ∀ i, HasRankAndHeckeDeterminant F (k+2) (w i)) (h : ∀ i, Sph F (w i) (Wh i))
    (hd : ∀ i j, ∀ V ∉ F.T, (w i V).prod = (w j V).prod) (i j : I) :
    oU (Wh i) (tp F.pi (a0 F k)) = oU (Wh j) (tp F.pi (a0 F k)) := by
  let z := fun E : B.HDiv ka K => tp F.pi fun _ : Fin (k+2) => E
  have zz : z 0 = 1 := funext fun _ => uniformizerDiagonal_zero₂
  have za (a b) : z (a+b) = z a * z b := torus_family_add _ (fun _ => a) fun _ => b
  let H : AddSubgroup (B.HDiv ka K) :=
    { carrier := {E | ∃ c : Om, c ≠ 0 ∧ ∀ l g, IsAdelicFamily g →
        Wh l (g * z E) = c * Wh l g}
      zero_mem' := ⟨1,one_ne_zero,fun l g _ => by rw [zz,mul_one,one_mul]⟩
      add_mem' := by
        rintro a b ⟨c,hc,u⟩ ⟨d,hd,v⟩
        exact ⟨d*c,mul_ne_zero hd hc,fun l g hg => by
          rw [za,← mul_assoc,v l _ (ad_mul hg (isAdelicFamily_tp_of_units _ _)),
            u l _ hg,mul_assoc]⟩
      neg_mem' := by
        rintro a ⟨c,hc,u⟩
        refine ⟨c⁻¹,inv_ne_zero hc,fun l g hg => ?_⟩
        have t := u l (g * z (-a)) (ad_mul hg (isAdelicFamily_tp_of_units _ _))
        rw [mul_assoc,← za,neg_add_cancel,zz,mul_one] at t
        rw [t,inv_mul_cancel_left₀ hc] }
  have gen (V) : Finsupp.single V 1 ∈ H := by
    have e : z (Finsupp.single V 1) = Pi.mulSingle V (Lo.pw (F.pi V) 1) :=
      tp_sg_eq_mulSingle _ V 1
    by_cases hV : V ∈ F.T
    · refine ⟨1,one_ne_zero,fun l g _ => ?_⟩
      rw [e,one_mul]
      exact sph_congr (h l) fun W hW => by
        rw [Pi.mul_apply,Pi.mulSingle_eq_of_ne (fun r : W = V => hW (r ▸ hV)),mul_one]
    refine ⟨(w i V).prod,Multiset.prod_ne_zero (weightsAdmissible (hw i) hV).2,
      fun l g hg => ?_⟩
    rw [e,sph_cen purityMain_kf hF (h l) hV hg,hd l i V hV]
  have all (E) : E ∈ H := by
    induction E using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add _ _ ha hb => exact add_mem ha hb
    | single V m => simpa using zsmul_mem (gen V) m
  obtain ⟨c,hc,eq⟩ := all ((k+1 : ℤ) • F.D)
  have t (l) : c * oU (Wh l) (tp F.pi (a0 F k)) = 1 := by
    rw [oU,← eq l _ (ad_map (fun _ _ => up_K matrix_identities_hold)
      (isAdelicFamily_tp_of_units _ _))]
    refine (sph_congr (h l) fun V hV => ?_).trans (h l).2.2.2.2
    rw [Pi.mul_apply,up_eq_pw_of_eq_tp_a0 matrix_identities_hold hV rfl]
    simp only [z,tp,← uniformizerDiagonal_add]
    congr 1
    funext a
    simp
    ring
  exact mul_left_cancel₀ hc ((t i).trans (t j).symm)

open Lean in
run_cmd do
  let axioms ← collectAxioms ``common_translate
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "common_translate depends on {ax}"
  logInfo m!"common_translate uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
