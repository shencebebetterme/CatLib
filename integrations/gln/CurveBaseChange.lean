/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:59:34 +08:00
-/
import integrations.gln.FrobeniusCover

/-! # Lifting Frobenius elements to an open subgroup

A Frobenius element that belongs to the subgroup of a finite cover
remains a Frobenius element upstairs at the very same absolute residue
degree. This also handles ramified extensions.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory FunctionFieldLFunctionRoots
open CommonElement ClosureIdentification
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k K k' K' : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  {p t ℓ : ℕ} [Fact p.Prime] [Fact t.Prime] [Fact ℓ.Prime] [CharP k t] [CharP k' t]

variable {H : Subgroup (GK K)} (T : Tr K' H)

def restriction : GK K' →* GK K := H.subtype.comp T.i.toMonoidHom

theorem restriction_cont : Continuous (restriction T) :=
  continuous_subtype_val.comp T.c

theorem place_exists {s : ValuationSubring (Cl K)} (hs : s ≠ ⊤) :
    ∃ v : P k K, below s = v.val :=
  ⟨⟨below s,algebraMap_finite_mem_below s,ValuationActionOrbits.below_ne_top hs⟩,rfl⟩

omit [Finite k] in
theorem not_top {v : P k K} {s : ValuationSubring (Cl K)} (e : below s = v.val) :
    s ≠ ⊤ := by
  rintro rfl
  exact v.property.2 e.symm

include t in
theorem same_frobenius (a : B.IsFunField k K) (b : B.IsFunField k' K')
    {v : P k K} {s : ValuationSubring (Cl K)} (e : below s = v.val)
    {g : GK K'} (fr : FrobAt (restriction T g) s) : FrobAt g (T.cm s) := by
  have : CharP K t := charP_of_injective_algebraMap (algebraMap k K).injective t
  have : CharP (Cl K) t := charP_of_injective_algebraMap (algebraMap K _).injective t
  have : CharP K' t := charP_of_injective_algebraMap (algebraMap k' K').injective t
  have : CharP (Cl K') t := charP_of_injective_algebraMap (algebraMap K' _).injective t
  have nt := not_top e
  obtain ⟨u,h⟩ := place_exists (k := k') (T.nt nt)
  obtain ⟨r,hr,card⟩ := CommonElement.card k t
  obtain ⟨m,hm,size⟩ := CommonElement.card k' t
  have f := (T.fr t g s (r * v.deg)).mpr ((frob_iff a hr card v e _).mp fr)
  obtain ⟨_,l,_⟩ := exists_frobenius_min_degree a card v s nt e
  obtain ⟨⟨x,hx⟩,j,k⟩ := exists_frobenius_min_degree b size u (T.cm s) (T.nt nt) h
  have eq : m * u.deg = r * v.deg := le_antisymm (j _ _ f) (l _ _ ((T.fr _ _ _ _).mp hx))
  exact k g (eq.symm ▸ f)

include t in
theorem cover_frobenius (a : B.IsFunField k K) (b : B.IsFunField k' K')
    {v : P k K} {x : GK K'} (hx : restriction T x ∈ (places k K).frobenius v) :
    ∃ u : P k' K', x ∈ (places k' K').frobenius u := by
  obtain ⟨s,e,g,fr,eq⟩ := hx
  have r : g = restriction T x⁻¹ := by rw [map_inv,← eq,inv_inv]
  obtain ⟨u,h⟩ := place_exists (k := k') (T.nt (not_top e))
  exact ⟨u,T.cm s,h,x⁻¹,same_frobenius T a b e (r ▸ fr),inv_inv _⟩

omit [Finite k] [CharP k t] in
theorem cover_inertia {s : ValuationSubring (Cl K')} {g : GK K'} (hs : s ≠ ⊤)
    (h : InertAt g s) : ∃ w : ValuationSubring (Cl K), w ≠ ⊤ ∧ InertAt (restriction T g) w := by
  obtain ⟨w,rfl⟩ := T.surj s
  exact ⟨w,fun b => hs (b ▸ rfl),(T.inert _ _).mp h⟩

include t p in
theorem field_of_cover (a : B.IsFunField k K) (hp : (p : k) ≠ 0) (h : IsOpen (H : Set (GK K))) :
    ∃ (k' K' : Type) (_ : Field k') (_ : Finite k') (_ : Field K') (_ : Algebra k' K')
      (_ : CharP k' t), B.IsFunField k' K' ∧ Nonempty (Tr K' H) := by
  have ok : IsFunctionFieldCharPrimeToEll p t k K :=
    ⟨Fact.out,fun e => hp (e.symm ▸ CharP.cast_eq_zero k t),inferInstance,inferInstance,a⟩
  obtain ⟨l,L,fl,fL,alg,j,i,_,_,hL,_,e,_⟩ := fieldOfCoverExists_holds p t k K ok H h
  exact ⟨l,L,fl,hL.2.2.1,fL,alg,hL.2.2.2.1,hL.2.2.2.2,
    ⟨⟨j,i.toMulEquiv,i.continuous,e⟩⟩⟩

theorem restriction_open (o : IsOpen (H : Set (GK K))) : IsOpenMap (restriction T) := by
  have : CompactSpace (GK K') := absoluteGaloisCompact_holds K'
  have a := T.c.isClosedEmbedding T.i.injective
  exact o.isOpenMap_subtype_val.comp (a.isInducing.isOpenMap (by
    rw [Set.range_eq_univ.mpr T.i.surjective]
    exact isOpen_univ))

theorem cover_dense (a : B.IsFunField k K) (o : IsOpen (H : Set (GK K)))
    {S : Set (P k K)} (few : S.Finite) :
    Dense {x : GK K' | ∃ v ∉ S, restriction T x ∈ (places k K).frobenius v} := by
  have d : Dense {g : GK K | ∃ v ∉ S, g⁻¹ ∈ (places k K).frobenius v} :=
    dense_setOf_of_forall_frobAt a _ few fun v hv w hw g hg => ⟨v,hv,w,hw,g,hg,rfl⟩
  have r : Dense {g : GK K | ∃ v ∉ S, g ∈ (places k K).frobenius v} := by
    apply ((Homeomorph.inv (GK K)).surjective.denseRange.dense_image
      (Homeomorph.inv (GK K)).continuous d).mono
    rintro _ ⟨g,hg,rfl⟩
    exact hg
  apply dense_iff_inter_open.mpr
  intro U u hU
  obtain ⟨_,⟨x,hx,rfl⟩,f⟩ := r.inter_open_nonempty _ (restriction_open T o U u) (hU.image _)
  exact ⟨x,hx,f⟩

open Lean in
run_cmd do
  for name in [``cover_frobenius, ``cover_inertia, ``field_of_cover, ``cover_dense] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
