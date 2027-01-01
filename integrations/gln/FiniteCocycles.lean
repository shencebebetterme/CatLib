/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:52:39 +08:00
-/
import integrations.gln.CosetTransfer

/-! # Universal cocycle coordinates for arbitrary finite quotients

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), LFunctions/GroupRingDeterminant/
TwistedGroupRingMap.lean. Use a Sylow subgroup in the geometric
image. Only its index needs to be invertible.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory UniversalCocycleFamily
open FoxDerivatives ConstantField₂ TwistedGroupRingMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {O : Type} [CommRing O] [Algebra O (PadicAlgClosure₃ l)]
  [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgClosure₃ l)]

theorem finite_family (hB : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H)
    (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H)
    {G : Type} [Group G] [Finite G] (π : H →* G)
    (πo : IsOpen (π.ker : Set H)) (πI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → π g = 1) :
    ∃ (J : Type) (_ : Fintype J) (ξ : J → De → MonoidAlgebra O G) (y : J → De),
      UniversalCocycleFamily.Fam l O (fun g : De => MonoidAlgebra.of O G (π g.1))
        {g | g.1.1 ∈ InertiaOff₂ Z} ξ y := by
  have hFG := freeProL_geometricGroup_of_frobeniusOnTower frobeniusOnTower_holds
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have hc : IsClosed (De : Set H) := by
    obtain ⟨hp, -, _, _, hK⟩ := hB
    convert (geometricSubgroupProfinite_holds p hp ka K hK).1.preimage
      (continuous_subtype_val (p := (· ∈ H)))
    ext g
    exact (hD g).trans (and_iff_right g.2)
  have : CompactSpace De := isCompact_iff_compactSpace.1 hc.isCompact
  let P : Sylow l (De.map π) := Classical.arbitrary _
  let N := P.toSubgroup.comap (π.subgroupMap De)
  let M := (P.toSubgroup.map (De.map π).subtype).comap π
  have mn (g : De) : g ∈ N ↔ g.1 ∈ M := by
    refine ⟨fun e => ⟨π.subgroupMap De g,e,rfl⟩,?_⟩
    rintro ⟨b,hb,h⟩
    change π.subgroupMap De g ∈ P.toSubgroup
    exact (show b = π.subgroupMap De g from Subtype.ext h) ▸ hb
  have mo : IsOpen (M : Set H) := Subgroup.isOpen_mono
    (show π.ker ≤ M from fun g hg => by
      change π g ∈ P.toSubgroup.map (De.map π).subtype
      rw [MonoidHom.mem_ker.mp hg];exact one_mem _) πo
  have no : IsOpen (N : Set De) := by
    convert mo.preimage (continuous_subtype_val (p := (· ∈ De)))
    ext g; exact mn g
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen no).isCompact
  let H' := M.map H.subtype
  have Ho : IsOpenGaloisSubgroup₂ H' := hH.isOpenMap_subtype_val _ mo
  have : CompactSpace H' := isCompact_iff_compactSpace.1 (H'.isClosed_of_isOpen Ho).isCompact
  obtain ⟨N',D',_,n1,n2,n3,n4,n5,⟨F,hF⟩,n6⟩ := hFG l p ka K hB H' Z Ho hZ hV
  let j : N →* H' := (H.subtype.comp (De.subtype.comp N.subtype)).codRestrict _
    fun g => ⟨_,(mn g.1).mp g.2,rfl⟩
  have hj : Topology.IsEmbedding j :=
    (Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.subtypeVal.comp
      Topology.IsEmbedding.subtypeVal)).codRestrict _ fun g : N => (j g).2
  obtain rfl : D' = j.range := by
    ext ⟨_,g,hg,rfl⟩
    rw [n2]
    refine ⟨fun h => ⟨⟨⟨g,(hD g).2 ⟨g.2,h.2⟩⟩,(mn _).mpr hg⟩,rfl⟩,fun ⟨k,hk⟩ => ?_⟩
    rw [← hk]; exact ⟨(j k).2,((hD _).1 k.1.2).2⟩
  obtain ⟨r,x,hx⟩ := free j hj N' n1 n3 {g | g.1 ∈ InertiaOff₂ Z}
    (fun g hg => n4 g (Or.inl hg)) (fun g hg h => conj_mem_inertiaOff₂ Z _ hg h) n5 _ (n6 F hF)
  let μ : N →* P := ((π.subgroupMap De).comp N.subtype).codRestrict _ fun g => g.2
  have μ1 (g : N) : μ g = 1 ↔ π g.1.1 = 1 :=
    ⟨fun e => congrArg (fun a : P => a.val.val) e,fun e => Subtype.ext (Subtype.ext e)⟩
  have μo : IsOpen (μ.ker : Set N) := by
    convert (πo.preimage (continuous_subtype_val (p := (· ∈ De)))).preimage
      (continuous_subtype_val (p := (· ∈ N)))
    ext g; exact μ1 g
  obtain ⟨ξ,hξ⟩ := exists_cocycle_family_of_open_ker (O := O) hx P.isPGroup' μ μo
    fun g hg => (μ1 g).mpr (πI _ hg)
  have := N.quotient_finite_of_isOpen no
  let _ := Fintype.ofFinite (De ⧸ N)
  obtain ⟨c,hc⟩ := (nu (l := l) (O := O) (Fintype.card (De ⧸ N)) (by
    rw [← Nat.card_eq_fintype_card,← Subgroup.index_eq_card]
    exact (P.toSubgroup.index_comap_of_surjective (π.subgroupMap_surjective De)).symm ▸
      P.not_dvd_index)).exists_left_inv
  let i := (De.map π).subtype.comp P.toSubgroup.subtype
  let b := MonoidAlgebra.mapDomainAlgHom O O i
  let κ := (MonoidAlgebra.of O G).comp (π.comp De.subtype)
  have u (g : De) (hg : g.val.val ∈ InertiaOff₂ Z) : π.subgroupMap De g = 1 :=
    Subtype.ext (πI _ hg)
  refine ⟨_,_,transfer_family N no (fun g hg => ?_) (fun g hg h => ?_) κ
    ((FoxDerivatives.lc (π.comp De.subtype) (πo.preimage continuous_subtype_val)).comp (MonoidAlgebra.of O G))
    (fun g hg => by simp [κ,πI g.val hg,MonoidAlgebra.one_def]) c hc (fun t g => b (ξ t g)) x ?_⟩
  · change π.subgroupMap De g ∈ P.toSubgroup
    rw [u g hg]; exact one_mem _
  · have := conj_mem_inertiaOff₂ Z _ hg h.1.1⁻¹
    rw [inv_inv,mul_assoc] at this; exact this
  intro d _ _ ρ
  have eq (g : N) : (ρ.comp b) (MonoidAlgebra.of O P (μ g)) = ρ (κ g.1) := by
    simp [b,κ,i,μ]
  have h := hξ d (ρ.comp b)
  simp only [eq] at h
  exact h

theorem open_family (hB : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H)
    (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H)
    {Λ : Type} [Ring Λ] [Algebra O Λ] (κ : H →* Λ)
    (ko : IsOpen (κ.ker : Set H)) (ki : ∀ g : H, g.1 ∈ InertiaOff₂ Z → κ g = 1) :
    ∃ (J : Type) (_ : Fintype J) (ξ : J → De → Λ) (y : J → De),
      UniversalCocycleFamily.Fam l O (fun g : De => κ g.1)
        {g | g.1.1 ∈ InertiaOff₂ Z} ξ y := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have := κ.ker.quotient_finite_of_isOpen ko
  let π := QuotientGroup.mk' κ.ker
  obtain ⟨J,_,ξ,y,h⟩ := finite_family (O := O) hB H Z hH hZ hV De hD π
    (by rwa [QuotientGroup.ker_mk']) (fun g hg => (QuotientGroup.eq_one_iff _).mpr (ki g hg))
  let b := MonoidAlgebra.lift O Λ _ (QuotientGroup.lift κ.ker κ (fun _ he => he))
  refine ⟨J,inferInstance,fun j g => b (ξ j g),y,fun d _ _ ρ => ?_⟩
  have eq (g : De) : (ρ.comp b) (MonoidAlgebra.of O _ (π g.val)) = ρ (κ g.val) := by
    simp [b,π]
  have a := h d (ρ.comp b)
  simp only [eq] at a
  exact a

open Lean in
run_cmd do
  for name in [``finite_family, ``open_family] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
