/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:10:38 +08:00
-/
import integrations.gln.OpenWeights
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces

/-! # The leading term of the zeta function on an open curve

Use the simple pole in the Rankin–Selberg formula in rank one. The
weight bound on zeros from the Weil theorem keeps the pole visible
after changing to the Frobenius point sum.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots AugmentationRepresentation LFunctionPoleBound
open Module Matrix

namespace AffineCurve
variable {A M : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  (κ : ℂ ≃+* PadicAlgCl ℓ) {i : M →* A} (C : AffineCurve i p)
local notation "L" => PadicAlgCl ℓ

omit [Fact p.Prime] in
theorem good_place : ∃ v : P C.k C.K, v ∉ C.cut := by
  have := FunctionFieldLFunctionRoots.infPl_holds C.k C.K C.global
  exact Infinite.exists_notMem_finset C.cut

private def unitSystem : Gal C.K ℓ 1 :=
  ⟨1,continuous_const,⊥,inferInstance,fun g a b => by
    change (1 : Matrix (Fin 1) (Fin 1) L) a b ∈ _
    rw [Subsingleton.elim a b,Matrix.one_apply_eq]
    exact one_mem _⟩

omit [Fact p.Prime] in
private theorem unit_irr : (C.unitSystem (ℓ := ℓ)).IsIrreducibleFiniteOrderDet C.k := by
  refine ⟨le_rfl,Set.finite_empty.subset ?_,?_,?_⟩
  · rintro _ ⟨_,_,h⟩
    exact (h (fun _ _ _ _ => rfl)).elim
  · apply top_unique
    intro X _
    have e : X = X 0 0 • (1 : Matrix (Fin 1) (Fin 1) L) := by
      ext a b
      simp [Subsingleton.elim a 0,Subsingleton.elim b 0]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩)
  · apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨1,one_pos,by ext; simp [unitSystem]⟩

variable (ℓ) in
def ones : Sat C.k C.K L := fun _ => {1}

include κ in
theorem unit_cusp (th : CurveTheorems) (hp : ℓ ≠ p)
    (hl : (ℓ : C.k) ≠ 0) {sq : L} (hq : sq ^ 2 = Nat.card C.k) :
    Cusp 1 sq (B2.sS C.cut) (C.ones ℓ) := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨T,c,h⟩ := th.cuspidal C.global hl hq κ.symm.toRingHom C.some_cut
    C.unitSystem C.unit_irr (fun _ _ _ _ _ => rfl)
  have t : T = C.ones ℓ := by
    funext v
    rw [(iv_and_eq_charpoly_roots_of_rt hB (h v)).2]
    change (1 : Matrix (Fin 1) (Fin 1) L).charpoly.roots = {1}
    simpa [Matrix.charpoly_one] using Polynomial.roots_X_sub_C (1 : L)
  exact t ▸ c.cusp

theorem zeta_pole (th : CurveTheorems) (hp : ℓ ≠ p) :
    ∃ Z P : Multiset L, (C.ones ℓ).IsPartialLFunction₄ (B2.sS C.cut) Z P ∧
      (Nat.card C.k : L) ∈ P ∧ (∀ z ∈ Z, ‖κ.symm z‖ ^ 2 ≤ Nat.card C.k) ∧
      ∀ z ∈ P, ‖κ.symm z‖ = Nat.card C.k := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨sq,hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card C.k : L) (show 0 < 2 by decide)
  have hl : (ℓ : C.k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C.k p]
    exact fun d => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp d).symm)
  have u := C.unit_cusp κ th hp hl hsq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, r3, -⟩ := th.cusp
  obtain ⟨gen,K1,om,ψ,fr⟩ := exists_genusZeroFrobeniusCriterion th.differentials C.global ℓ
  obtain ⟨U,V,a,_,dj,po⟩ := r3 C.k C.K _ gen K1 om ψ 1 fr sq C.cut _ hsq C.some_cut u 1 _ u
  have o : (C.ones ℓ).mul (C.ones ℓ).inv = C.ones ℓ := by
    funext v
    simp [Sat.mul,Sat.inv,ones]
  rw [o] at a
  have pure : IsPureOffSet C.unitSystem C.cut (C.ones ℓ) κ.symm.toRingHom := by
    refine ⟨C.some_cut,fun v _ => ⟨⟨fun _ _ _ _ => rfl,fun s _ g _ => ?_⟩,?_⟩⟩
    · change (1 : Matrix (Fin 1) (Fin 1) L).charpoly.roots = {1}
      simpa [Matrix.charpoly_one] using Polynomial.roots_X_sub_C (1 : L)
    · simp [ones]
  obtain ⟨Z,P,b,z,w⟩ := (th.weight C.k C.K ℓ sq 1 C.global hl hsq _ _ _ _ pure).1
  have pos : (0 : ℝ) < Nat.card C.k := Nat.cast_pos.mpr Nat.card_pos
  have nv : 0 ∉ V := by
    intro h
    have tw := (po 0).mp (by rwa [mul_zero])
    obtain ⟨v,hv⟩ := C.good_place
    have m := tw v (mt mS.mp hv)
    simp [Sat.tw,ones,zero_pow (Nat.ne_of_gt (d1 hB v))] at m
  have eq := LFunctionPoleBound.eq a.1 nv b.1 (zero_not_mem_of_norm_eq_pos pos w)
    (fun n hn => (a.2 n hn).symm.trans (b.2 n hn))
  have mem : (Nat.card C.k : L) ∈ V := by
    rw [← hsq,← mul_one (sq ^ 2),po]
    intro v _
    simp [Sat.tw]
  have m : (Nat.card C.k : L) ∈ V + Z := Multiset.mem_add.mpr (Or.inl mem)
  rw [eq] at m
  exact ⟨Z,P,b,(Multiset.mem_add.mp m).resolve_right (dj _ mem),z,w⟩

include κ in
theorem Constants.zeta {C : AffineCurve i p} (F : C.Constants) (th : CurveTheorems)
    (hp : ℓ ≠ p) :
    ∃ Z P : Multiset ℂ, (Nat.card C.k : ℂ) ∈ P ∧ 0 ∉ Z ∧
      (∀ z ∈ Z, ‖z‖ ^ 2 ≤ Nat.card C.k) ∧ (∀ z ∈ P, ‖z‖ = Nat.card C.k) ∧
      ∀ n : ℕ, 1 ≤ n → F.total (fun _ => 1) n =
        (P.map (· ^ n)).sum - (Z.map (· ^ n)).sum := by
  obtain ⟨Z,P,h,q,z,w⟩ := C.zeta_pole κ th hp
  refine ⟨Z.map κ.symm,P.map κ.symm,
    Multiset.mem_map.mpr ⟨_,q,map_natCast _ _⟩,?_,?_,?_,fun n hn => ?_⟩
  · intro m
    obtain ⟨x,hx,eq⟩ := Multiset.mem_map.mp m
    exact h.1 ((map_eq_zero_iff κ.symm κ.symm.injective).mp eq ▸ hx)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact z a ha
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact w a ha
  let ρ : Representation ℂ A ℂ := 1
  have c : PlaceContinuous κ.toRingHom ρ := PlaceContinuous.const 1
  have e : FiniteCoefficients κ ρ := by
    refine ⟨⊥,inferInstance,fun g i j => ?_⟩
    change matrixPlace ℂ κ 1 i j ∈ _
    rw [map_one,Matrix.one_apply]
    split <;> simp
  have loc : C.localRoots κ ρ = C.ones ℓ := by
    funext v
    change (matrixPlace ℂ κ 1).transpose.charpoly.roots = {1}
    rw [map_one,Matrix.transpose_one,Matrix.charpoly_one,Fintype.card_fin,
      finrank_self,pow_one]
    exact Polynomial.roots_X_sub_C (1 : L)
  have one : (fun g => character ρ g⁻¹) = (fun _ => (1 : ℂ)) := by
    funext g
    change LinearMap.trace ℂ ℂ 1 = 1
    rw [LinearMap.trace_one,finrank_self,Nat.cast_one]
  rw [← one,F.local_formula th.rational hp c e n hn,loc,h.2 n hn,map_sub]
  simp only [psm,map_multiset_sum,Multiset.map_map,Function.comp_def,map_pow]

end AffineCurve
end CatLib.Frobenius.Gln
