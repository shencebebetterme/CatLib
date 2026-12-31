/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:36:41 +08:00
-/
import integrations.gln.CurveTraceClasses

/-! # Trace residues on the full open -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace TameLine
open External.Companion.Affine External.Companion.Affine.NormalExtension
variable {J k V : Type} [Field k] [Finite k] [Finite J] {A : ProfiniteGrp.{0}}
    [IsIntegrallyClosed (MvPolynomial J k)]
    {π : (NormalExtension.generic (MvPolynomial J k)).G →* A} {D : MvPolynomial J k}
    {t p ℓ r n : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ A V} {S : Set (PadicAlgCl ℓ)} {δ : ℝ}
open External.Companion.Affine.Jets Polynomial RatFuncValuations RatFuncFinitePlaces
variable {Q : Type} [Group Q] [TopologicalSpace Q]
    {q : (NormalExtension.generic (MvPolynomial J k)).G →* Q}
    {E : MvPolynomial J k} {f : J → k[X]}
local notation "R₀" => MvPolynomial J k
local notation "M₀" => NormalExtension.generic R₀
local notation "Ω₀" => Cl (RatFunc k)
local notation "Γ₀" => GK (RatFunc k)
variable [Finite Q] [DiscreteTopology Q] (T : System t D π κ ι ρ S r)
    (u : (NormalExtension.generic (MvPolynomial J k)).Unramified E q)
    (c : Continuous q) (onto : Function.Surjective q) (ne : E ≠ 0) (le : D ∣ E)
    (v : ClassValues (values t u π ι ρ) δ)

include T c onto ne le in
theorem extend_kernel : (M₀).Unramified D ((QuotientGroup.mk' v.kernel).comp q) := by
  have k : (M₀).inertia D ⊆ (v.kernel.comap q : Set (M₀).G) := by
    apply unramified_of_lines t u c onto ne
    intro f nz C s w m g h
    obtain ⟨τ,r⟩ := T.witness le nz C
    apply v.belongs s (r.agrees u le v T.un)
    intro y
    rw [character,character,map_mul τ,r.kill w m _ h,one_mul]
  exact fun g m => (QuotientGroup.eq_one_iff _).mpr (k m)

include T c onto ne le in
theorem kernel_estimate {d : ℕ+} (x : Point D t d)
    (m : q ((M₀).atPoint (evalPoint x)).g ∈ v.kernel) :
    dist (ι (reading π ρ (evalPoint x))) (ι (character ρ 1)) ≤ δ := by
  obtain ⟨f,_,s,a⟩ := supply (all_classes u c onto (affine_point t ne))
    {sample x} (Finset.singleton_nonempty _) (by simp) 0 0
  obtain ⟨C⟩ := Line.realization c s.good u
  obtain ⟨τ,w⟩ := T.witness le s.good C
  let j := QuotientGroup.mk' v.kernel
  have un := extend_kernel T u c onto ne le v
  obtain ⟨g,hg,eq⟩ := w.through j QuotientGroup.continuous_mk (dvd_refl D) un x
    (a _ (Finset.mem_singleton_self _))
  have one : (un.classes t).frob d x = 1 := inv_eq_one.mpr ((QuotientGroup.eq_one_iff _).mpr m)
  rw [one] at hg
  have z : C.map g ∈ v.kernel := (QuotientGroup.eq_one_iff _).mp (isConj_one_right.mp hg.symm)
  have e : character τ 1 = character ρ 1 := by rw [character,character,map_one τ,map_one ρ]
  rw [← eq,← e]
  exact v.near (w.agrees u le v T.un) z

include T c onto ne le v in
theorem descended_estimate :
    ∃ N : OpenNormalSubgroup ((M₀).Fundamental D),
      ∀ (d : ℕ+) (x : Point D t d), (((M₀).unramified D).classes t).frob d x ∈ N →
        dist (ι (reading π ρ (evalPoint x))) (ι (character ρ 1)) ≤ δ := by
  let j := QuotientGroup.mk' v.kernel
  have : DiscreteTopology (Q ⧸ v.kernel) := QuotientGroup.discreteTopology (isOpen_discrete _)
  have cj : Continuous j := continuous_of_discreteTopology
  obtain ⟨l,cl,e⟩ := (extend_kernel T u c onto ne le v).factor (cj.comp c)
  have op : IsOpen (l.ker : Set ((M₀).Fundamental D)) :=
    (isOpen_discrete ({1} : Set (Q ⧸ v.kernel))).preimage cl
  refine ⟨⟨⟨l.ker,op⟩,inferInstance⟩,fun d x m => kernel_estimate T u c onto ne le v x ?_⟩
  change l ((M₀).project D ((M₀).atPoint (evalPoint x)).g)⁻¹ = 1 at m
  rw [map_inv,e,inv_eq_one] at m
  exact (QuotientGroup.eq_one_iff _).mp m

end TameLine
end CatLib.Frobenius.Gln
