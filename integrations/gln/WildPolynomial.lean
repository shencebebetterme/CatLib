/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:00:31 +08:00
-/
import integrations.gln.EulerPolynomial

/-! # Polynomiality for the wild twists in the finite comparison

The open-kernel system is arbitrary on the other ramified places.
The geometric unit required by the split trace formula comes from
wild inertia at one of the omitted places.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory TwistedGroupRingMap
open BrauerInductionTensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {S T : ValuationSubringSet K} {J : Set (GK K)}
    {c : GK K → PadicAlgClosureIntegers₅ l} {D : ClosureValuationSubring K → ℤ}
    {R : Type} [CommRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] {d : ℕ}

theorem root_difference_unit {O : Type} [CommRing O] [IsDomain O]
    {x : O} (h : x ^ p = 1) (z : x ≠ 1) (u : IsUnit (p : O)) : IsUnit (1 - x) := by
  have e := geom_sum_mul x p
  rw [h,sub_self] at e
  have a := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr z)
  apply isUnit_of_dvd_unit _ u
  have m : (1 - x) ∣ ∑ i ∈ Finset.range p, ((1 : O)^i - x^i) :=
    Finset.dvd_sum fun i _ => sub_dvd_pow_sub_pow _ _ _
  simpa [Finset.sum_sub_distrib,a] using m

theorem wild_polynomial (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (z : WildCharacterFrame p T S J c D)
    {M : MatrixValuedFunction (GK K) R d}
    (o : IsOpenKernelRepresentation ⊤ (InertiaOff₂ (T ∪ S) ∪ J) M) :
    ∃ P, IsLFunctionQuotient p ⊤ (T ∪ S)
      (k1 (sc (ProductFormulaTraceTheory.up R c) M)) P 1 := by
  let H : Subgroup (GK K) := ⊤
  have ho : IsOpenGaloisSubgroup₂ H := isOpen_univ
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen ho).isCompact
  have hz := z.fin.1.union z.fin.2.1
  obtain ⟨V,hV,v⟩ := z.fin.2.2.2.2.1
  have nz : ∃ V ∈ T ∪ S, V ≠ ⊤ := ⟨V,Or.inr hV,v⟩
  obtain ⟨s,hs⟩ := RankOneTwistsMain.up1 V
  have a := RankOneTwistsMain.nt (show below s ≠ ⊤ by rwa [hs])
  obtain ⟨g,hg,ig,ne⟩ := z.wi.2.2.2.2 s a (hs.symm ▸ hV)
  obtain ⟨N,De,_,_,hd,nd,hn,_⟩ :=
    freeProL_geometricGroup_of_frobeniusOnTower frobeniusOnTower_holds l p ka K h H _ ho hz nz
  let b : H := ⟨g,trivial⟩
  have bg : b ∈ De := by
    obtain ⟨⟨s,ns,bs,t⟩,m⟩ := z.wi.1 hg
    exact nd (hn b (Or.inr ⟨⟨s,ns,Or.inr bs,t⟩,m⟩))
  let f : H →* Matrix (Fin d) (Fin d) R :=
    ⟨⟨fun x => M x,o.1.1⟩,fun x y => o.1.2 _ x.2 _ y.2⟩
  have fo : IsOpen (f.ker : Set H) := by
    convert o.2.1.preimage (continuous_subtype_val (p := (· ∈ H)))
    ext x; exact (and_iff_right x.2).symm
  let G := H ⧸ f.ker
  have : Finite G := f.ker.quotient_finite_of_isOpen fo
  let q := QuotientGroup.mk' f.ker
  let O := ↥(PadicAlgClosureIntegers₅ l)
  obtain ⟨c1,c2⟩ := isMultiplicativeOn_rankOne_iff.mp z.wi.2.2.1.1
  let χ : H →* O := ⟨⟨fun x => c x,c1⟩,fun x y => c2 _ x.2 _ y.2⟩
  have co : IsOpen (χ.ker : Set H) := by
    convert z.wi.2.2.1.2.1.preimage (continuous_subtype_val (p := (· ∈ H)))
    ext x; exact (o1_one.symm).trans (and_iff_right x.2).symm
  let π := TwistedGroupRingMap.tw q χ.toHomUnits⁻¹
  have po : IsOpen (π.ker : Set H) := by
    apply Subgroup.isOpen_mono (H₁ := f.ker ⊓ χ.ker) _ (fo.inter co)
    intro x hx
    have t : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx.1
    have e : χ.toHomUnits x = 1 := Units.ext hx.2
    simp [MonoidHom.mem_ker,π,TwistedGroupRingMap.tw,t,e,MonoidAlgebra.one_def]
  have pi (x : H) (hx : x.1 ∈ InertiaOff₂ (T ∪ S)) : π x = 1 := by
    obtain ⟨s,⟨ns,bs⟩,i⟩ := hx
    have t : q x = 1 := (QuotientGroup.eq_one_iff _).mpr
      (o.2.2 x x.2 (.inl ⟨s,⟨ns,bs⟩,i⟩))
    have e : χ.toHomUnits x = 1 := Units.ext (o1_one.mp
      (z.wi.2.2.1.2.2 x x.2 ⟨s,⟨ns,fun r => bs (.inr r)⟩,i⟩))
    simp [π,TwistedGroupRingMap.tw,t,e,MonoidAlgebra.one_def]
  have unit : IsUnit (1 - π b) := by
    have t : q b = 1 := (QuotientGroup.eq_one_iff _).mpr (o.2.2 g trivial (.inr hg))
    have e : χ.toHomUnits⁻¹ b ≠ 1 := by
      rw [MonoidHom.inv_apply]
      apply mt (fun e => (_root_.inv_eq_one.mp e))
      exact fun h => ne (congrArg Units.val h)
    have m : IsUnit (1 - (χ.toHomUnits⁻¹ b).val) := by
      apply root_difference_unit (p := p) _ (fun z => e (Units.ext z))
        (nu (l := l) _ (fun r => h.2.1 ((Nat.prime_dvd_prime_iff_eq Fact.out h.1).mp r)))
      rw [MonoidHom.inv_apply,← map_inv]
      exact z.wi.2.2.2.1 _
    have eq : π b = algebraMap O (MonoidAlgebra O G) (χ.toHomUnits⁻¹ b).val := by
      simp [π,TwistedGroupRingMap.tw,t]
    rw [eq,← map_one (algebraMap O (MonoidAlgebra O G)),← map_sub]
    exact m.map _
  let ν : H →* Matrix (Fin d) (Fin d) R :=
    ⟨⟨fun x => (f x⁻¹)ᵀ,by simp⟩,fun x y => by simp⟩
  let v := QuotientGroup.lift f.ker ν (fun x hx => by
    change (f x⁻¹)ᵀ = 1
    rw [MonoidHom.mem_ker.mp (f.ker.inv_mem hx),transpose_one])
  let ρ := MonoidAlgebra.lift O _ _ v
  refine euler_polynomial h Subtype.val_injective
    H _ ho hz nz De hd π po pi ⟨b,bg⟩ unit ρ _ fun x => ?_
  have e : ρ (π x) = (algebraMap O R (c x.val⁻¹) • M x.val⁻¹)ᵀ := by
    change ρ (MonoidAlgebra.single (q x) (χ.toHomUnits⁻¹ x).val) = _
    rw [MonoidAlgebra.lift_single,MonoidHom.inv_apply,← map_inv,transpose_smul,algebraMap_smul]
    rfl
  rw [e,k1,← reverse_charpoly,← reverse_charpoly,charpoly_transpose]
  rfl

open Lean in
run_cmd do
  for name in [``root_difference_unit, ``wild_polynomial] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
