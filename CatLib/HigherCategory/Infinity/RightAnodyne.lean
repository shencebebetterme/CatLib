/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Pairing.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou, Jack McKoen
-/
public import CatLib.HigherCategory.Infinity.Cofinal
public import CatLib.HigherCategory.Infinity.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Op
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

@[expose] public section
/-! # Homotopy lifting for right fibrations and cofinality of deformation retracts -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty HomotopicalAlgebra

namespace SSet.S.IsUniquelyCodimOneFace

variable {X : SSet.{u}} {x y : X.S}

set_option backward.isDefEq.respectTransparency.types false in
/-- The index of the opposite of a face relation is the reverse of its index. -/
lemma index_op (hxy : x.IsUniquelyCodimOneFace y) {d : ℕ} (hd : x.dim = d)
    (hd' : (S.opEquiv.symm x).dim = d) :
    hxy.op.index hd' = (hxy.index hd).rev := by
  obtain ⟨dx, x, rfl⟩ := x.mk_surjective
  obtain ⟨dy, y, rfl⟩ := y.mk_surjective
  obtain rfl : dy = dx + 1 := hxy.dim_eq
  obtain rfl : dx = d := hd
  symm
  refine (hxy.op.δ_eq_iff hd' _).1 ?_
  have h := hxy.δ_index rfl
  simp only [cast_simplex_rfl] at h
  simp only [op_δ, Fin.rev_rev]
  exact congrArg opObjEquiv.symm h

end SSet.S.IsUniquelyCodimOneFace

namespace SSet.Subcomplex.Pairing

variable {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing)

/-- A proper pairing has *no initial index* if no type (II) simplex is the face of index `0`
of its type (I) simplex, so that only horns `Λ[d + 1, i]` with `i ≠ 0` occur. -/
def IndexNeZero [P.IsProper] : Prop :=
  ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ 0

/-- A proper pairing has *no final index* if no type (II) simplex is the last face of its
type (I) simplex. -/
def IndexNeLast [P.IsProper] : Prop :=
  ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ Fin.last _

/-- The opposite of a pairing without final index has no initial index. -/
lemma IndexNeLast.op [P.IsProper] (h : P.IndexNeLast) : P.op.IndexNeZero := by
  intro x d hd
  have h₁ := h ⟨Subcomplex.N.opEquiv x.1, x.2⟩ (d := d) hd
  have h₂ := (P.isUniquelyCodimOneFace ⟨Subcomplex.N.opEquiv x.1, x.2⟩).index_op hd hd
  intro h₀
  apply h₁
  rw [← Fin.rev_rev (Fin.last _), Fin.rev_last, ← h₀]
  exact (Fin.rev_rev _).symm.trans (congrArg Fin.rev h₂.symm)

/-- Transport along an isomorphism preserves the absence of an initial index. -/
lemma IndexNeZero.ofIso [P.IsProper] (h : P.IndexNeZero) {Y : SSet.{u}} {B : Y.Subcomplex}
    (e : Y ≅ X) (hA : A.preimage e.hom = B) : (P.ofIso e hA).IndexNeZero := by
  rintro ⟨b, hb⟩ d hd
  obtain ⟨a, rfl⟩ := (N.orderIsoOfIso e hA).symm.surjective b
  simp only [ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hb
  simpa only [P.ofIso_index e hA ⟨a, hb⟩ hd] using h ⟨a, hb⟩ hd

end SSet.Subcomplex.Pairing

namespace SSet.Subcomplex.PairingCore

variable {X : SSet.{u}} {A : X.Subcomplex} (h : A.PairingCore)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pairing of a pairing core whose indices are never final has no final index. -/
lemma indexNeLast_pairing [h.IsProper] (hh : ∀ s, h.index s ≠ Fin.last _) :
    h.pairing.IndexNeLast := by
  intro x d hd
  obtain ⟨s, rfl⟩ := h.equivII.surjective x
  subst hd
  simpa using hh s

end SSet.Subcomplex.PairingCore

namespace SSet.prodStdSimplex

open Subcomplex

/-- The pairing for `(Λ[m + 1, k] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n])` with `k` not final has no
final index. -/
lemma indexNeLast_pairingCore {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    (pairingCore.{u} k n).pairing.IndexNeLast :=
  (pairingCore.{u} k n).indexNeLast_pairing fun s ↦ by
    dsimp [pairingCore]
    simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The pairing for `(Λ[m + 1, m + 1] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n])` has no initial index. -/
lemma indexNeZero_pairing_last (m n : ℕ) :
    (pairing.{u} (Fin.last (m + 1)) n).IndexNeZero := by
  have key : ∀ (P : (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n]).Pairing)
      [P.IsProper], P = pairing.{u} (Fin.last (m + 1)) n → P.IndexNeZero := by
    intro P _ hP
    dsimp only [pairing] at hP
    rw [dite_eq_left rfl] at hP
    subst hP
    exact ((indexNeLast_pairingCore 0 n).op).ofIso _ _ _
  exact key _ rfl

end SSet.prodStdSimplex

namespace InfinityCat

variable {S T X B : SSet.{u}}

/-- The inclusions of the horns `Λ[n + 1, i]` with `i ≠ 0` into the standard simplices. -/
inductive rightHornInclusions : MorphismProperty SSet.{u}
  | mk {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0) : rightHornInclusions Λ[n + 1, i].ι

/-- A map is a right fibration exactly when it has the right lifting property against the
inclusions of the horns `Λ[n + 1, i]` with `i ≠ 0`. -/
lemma isRightFibration_iff_rlp (q : X ⟶ T) :
    IsRightFibration q ↔ rightHornInclusions.{u}.rlp q := by
  constructor
  · rintro hq _ _ _ ⟨i, hi⟩
    refine ⟨fun {f g} sq ↦ ?_⟩
    obtain ⟨σ, h₁, h₂⟩ := hq _ i (Fin.pos_of_ne_zero hi) f g sq.w
    exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩
  · intro hq n i hi σ₀ τ h
    have := hq _ (rightHornInclusions.mk i (Fin.pos_iff_ne_zero.mp hi))
    have sq : CommSq σ₀ Λ[n + 1, i].ι q τ := ⟨h⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The inclusion of a subcomplex with a regular pairing all of whose horns `Λ[d + 1, i]`
have `i ≠ 0` has the left lifting property against right fibrations. -/
lemma llp_of_pairing {Y : SSet.{u}} {A : Y.Subcomplex} (P : A.Pairing) [P.IsRegular]
    (hP : ∀ x : P.II, (P.isUniquelyCodimOneFace x).index rfl ≠ 0) :
    rightHornInclusions.{u}.rlp.llp A.ι :=
  transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
        (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [pushouts_le_iff, coproducts_le_iff]
      rintro _ _ _ ⟨c⟩
      exact le_llp_rlp _ _ (rightHornInclusions.mk c.index (hP c.s))⟩

/-- The inclusion of `(Λ[m + 1, m + 1] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n])` into `Δ[m + 1] ⊗ Δ[n]`
has the left lifting property against right fibrations. -/
lemma llp_unionProd_horn_boundary (m n : ℕ) :
    rightHornInclusions.{u}.rlp.llp
      (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n]).ι :=
  llp_of_pairing (prodStdSimplex.pairing _ n)
    (fun x ↦ prodStdSimplex.indexNeZero_pairing_last m n x rfl)

open MonoidalClosed in
/-- The pushout-product of a monomorphism with the inclusion of the horn `Λ[m + 1, m + 1]`
has the left lifting property against right fibrations. -/
lemma llp_pushoutObjObj_ι {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (m : ℕ)
    (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj i Λ[m + 1, Fin.last (m + 1)].ι) :
    rightHornInclusions.{u}.rlp.llp sq₁₂.ι := by
  intro E B' p hp
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
    Λ[m + 1, Fin.last (m + 1)].ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (MorphismProperty.monomorphisms _).rlp sq₁₃'.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact llp_unionProd_horn_boundary m n _ hp

/-- Relative homotopy lifting for right fibrations, from the end `1`: a homotopy `H` in the
base, a lift `v` of its end at `1`, and a lift `u` of `H` on the source of a monomorphism `i`,
compatible with `v`, extend to a lift of `H`. -/
theorem exists_homotopy_lift {q : X ⟶ T} (hq : IsRightFibration q) {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] (H : B ⊗ Δ[1] ⟶ T) (u : A ⊗ Δ[1] ⟶ X) (v : B ⟶ X)
    (hu : u ≫ q = (i ▷ Δ[1]) ≫ H) (hv : v ≫ q = ι₁ ≫ H) (huv : i ≫ v = ι₁ ≫ u) :
    ∃ L : B ⊗ Δ[1] ⟶ X, L ≫ q = H ∧ (i ▷ Δ[1]) ≫ L = u ∧ ι₁ ≫ L = v := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hl : HasLiftingProperty sq.ι q :=
    llp_pushoutObjObj_ι i 0 sq q ((isRightFibration_iff_rlp q).1 hq)
  have e : ∀ Z : SSet.{u}, Z ◁ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι = fst _ _ ≫ ι₁ :=
    fun Z ↦ by rw [horn_one_one_ι, whiskerLeft_const_one]
  have hinl : sq.inl ≫ sq.ι = fst _ _ ≫ ι₁ := sq.inl_ι.trans (e B)
  have hinr : sq.inr ≫ sq.ι = i ▷ Δ[1] := sq.inr_ι
  let top : sq.pt ⟶ X := sq.isPushout.desc (fst _ _ ≫ v) u (by
    change (i ▷ _) ≫ fst _ _ ≫ v = (A ◁ _) ≫ u
    rw [e A, whiskerRight_fst_assoc, huv, Category.assoc])
  have htl : sq.inl ≫ top = fst _ _ ≫ v := sq.isPushout.inl_desc _ _ _
  have htr : sq.inr ≫ top = u := sq.isPushout.inr_desc _ _ _
  have sqc : CommSq top sq.ι q H := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% htl, reassoc_of% hinl, hv]
    · rw [reassoc_of% htr, reassoc_of% hinr, hu]⟩
  refine ⟨sqc.lift, sqc.fac_right, ?_, ?_⟩
  · rw [← hinr, Category.assoc, sqc.fac_left, htr]
  · have h₁ : (ι₁ : B ⟶ B ⊗ Δ[1]) = lift (𝟙 B) (const hornOneVertex) ≫ sq.inl ≫ sq.ι := by
      rw [hinl, lift_fst_assoc, Category.id_comp]
    rw [h₁, Category.assoc, Category.assoc, sqc.fac_left, htl, lift_fst_assoc, Category.id_comp]

namespace mapOver

variable (p : S ⟶ T) (q : X ⟶ T)

/-- The evaluation map `S ⊗ Map_T(S, X) ⟶ X`. -/
noncomputable def ev : S ⊗ mapOver p q ⟶ X where
  app n := ↾fun sh ↦ sh.2.1.app n
    ((sh.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (S ⊗ stdSimplex.obj n.unop).obj n)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun sh ↦ ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply sh.2.1 φ
      ((sh.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (S ⊗ stdSimplex.obj n.unop).obj n))
    change sh.2.1.app m ((S.map φ sh.1, stdSimplex.objEquiv.symm (𝟙 _ ≫ φ.unop)) :
        (S ⊗ stdSimplex.obj n.unop).obj m) =
      sh.2.1.app m ((S.map φ sh.1, stdSimplex.objEquiv.symm (φ.unop ≫ 𝟙 _)) :
        (S ⊗ stdSimplex.obj n.unop).obj m)
    rw [Category.id_comp, Category.comp_id]

/-- The evaluation map lies over `T`. -/
lemma ev_comp : ev p q ≫ q = fst _ _ ≫ p := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun sh ↦ ?_
  exact congrArg (fun f : S ⊗ stdSimplex.obj n.unop ⟶ T ↦ f.app n
    ((sh.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (S ⊗ stdSimplex.obj n.unop).obj n)) sh.2.2

/-- The map `Z ⟶ Map_T(S, X)` classified by a map `S ⊗ Z ⟶ X` over `T`. -/
noncomputable def curry {Z : SSet.{u}} (Φ : S ⊗ Z ⟶ X) (hΦ : Φ ≫ q = fst S Z ≫ p) :
    Z ⟶ mapOver p q where
  app n := ↾fun z ↦ ⟨(S ◁ SSet.yonedaEquiv.symm z) ≫ Φ, by
    rw [Category.assoc, hΦ, whiskerLeft_fst_assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    change (S ◁ SSet.yonedaEquiv.symm (Z.map φ z)) ≫ Φ =
      (S ◁ stdSimplex.map φ.unop) ≫ (S ◁ SSet.yonedaEquiv.symm z) ≫ Φ
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- A simplex of `Map_T(S, X)` is recovered from its classifying map by evaluation. -/
lemma whiskerLeft_yonedaEquiv_symm_ev {n : SimplexCategoryᵒᵖ} (h : (mapOver p q).obj n) :
    (S ◁ SSet.yonedaEquiv.symm h) ≫ ev p q = h.1 := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun sα ↦ ?_
  obtain ⟨s, α⟩ := sα
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective α
  change h.1.app m ((s, stdSimplex.objEquiv.symm (𝟙 _ ≫ f)) :
    (S ⊗ stdSimplex.obj n.unop).obj m) = _
  rw [Category.id_comp]

/-- Two maps into `Map_T(S, X)` with the same composite with the evaluation are equal. -/
lemma hom_ext {Z : SSet.{u}} {z z' : Z ⟶ mapOver p q}
    (h : (S ◁ z) ≫ ev p q = (S ◁ z') ≫ ev p q) : z = z' := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext ?_
  rw [← whiskerLeft_yonedaEquiv_symm_ev p q (z.app n w),
    ← whiskerLeft_yonedaEquiv_symm_ev p q (z'.app n w), ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h]

/-- Evaluating the map classified by `Φ` gives back `Φ`. -/
lemma whiskerLeft_curry_ev {Z : SSet.{u}} (Φ : S ⊗ Z ⟶ X) (hΦ : Φ ≫ q = fst S Z ≫ p) :
    (S ◁ curry p q Φ hΦ) ≫ ev p q = Φ := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun sz ↦ ?_
  obtain ⟨s, z⟩ := sz
  change Φ.app n ((s, Z.map (𝟙 _) z) : (S ⊗ Z).obj n) = Φ.app n ((s, z) : (S ⊗ Z).obj n)
  rw [show Z.map (𝟙 n) = 𝟙 _ from Z.map_id n]
  rfl

/-- Restriction along `p` is compatible with the evaluation maps. -/
lemma whiskerLeft_restrict_ev :
    (S ◁ restrict p q) ≫ ev p q = (p ▷ _) ≫ ev (𝟙 T) q :=
  rfl

/-- Composition with a map `i : S ⟶ T` over `B`, as a map `Map_B(T, X) ⟶ Map_B(S, X)`. -/
noncomputable def precomp (i : S ⟶ T) {p : S ⟶ B} {π : T ⟶ B} (hi : i ≫ π = p) (q : X ⟶ B) :
    mapOver π q ⟶ mapOver p q where
  app n := ↾fun h ↦ ⟨(i ▷ _) ≫ h.1, by
    rw [Category.assoc, h.2, whiskerRight_fst_assoc, hi]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (i ▷ _) ≫ (T ◁ stdSimplex.map φ.unop) ≫ x.1 =
      (S ◁ stdSimplex.map φ.unop) ≫ (i ▷ _) ≫ x.1
    rw [← Category.assoc, ← Category.assoc, whisker_exchange]

/-- Composition with a map over the base is compatible with the evaluation maps. -/
lemma whiskerLeft_precomp_ev (i : S ⟶ T) {p : S ⟶ B} {π : T ⟶ B} (hi : i ≫ π = p)
    (q : X ⟶ B) : (S ◁ precomp i hi q) ≫ ev p q = (i ▷ _) ≫ ev π q :=
  rfl

/-- Restriction along a composite `j ≫ ρ` is restriction along `ρ` followed by composition
with `j`. -/
lemma restrict_comp_precomp (j : S ⟶ T) (ρ : T ⟶ B) (q : X ⟶ B) :
    restrict ρ q ≫ precomp j rfl q = restrict (j ≫ ρ) q := by
  apply hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_restrict_ev, whiskerLeft_restrict_ev,
    comp_whiskerRight, Category.assoc]

end mapOver

open modelCategoryQuillen in
/-- A map with the right lifting property against the boundary inclusions `∂Δ[n] ⟶ Δ[n]` has a
section that is a homotopy inverse. -/
theorem exists_section_of_hasLiftingProperty_boundary {N M : SSet.{u}} (f : N ⟶ M)
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f) :
    ∃ g : M ⟶ N, g ≫ f = 𝟙 M ∧ Nonempty (Homotopy (f ≫ g) (𝟙 N)) := by
  have hmono : (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hf n
  have hemp₀ : IsEmpty (((⊥ : M.Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x ↦ x.2.elim⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty (X := ((⊥ : M.Subcomplex) : SSet.{u})) N
  have sq₀ : CommSq e (⊥ : M.Subcomplex).ι f (𝟙 M) := ⟨hom_ext_of_isEmpty_vertex _ _⟩
  have := hmono _ (MorphismProperty.monomorphisms.infer_property (⊥ : M.Subcomplex).ι)
  have hg : sq₀.lift ≫ f = 𝟙 M := sq₀.fac_right
  let W₀ : (N ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₀ : N ⟶ N ⊗ Δ[1])
  let W₁ : (N ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₁ : N ⟶ N ⊗ Δ[1])
  have bsq : Subcomplex.BicartSq (W₀ ⊓ W₁) W₀ W₁ (W₀ ⊔ W₁) := ⟨rfl, rfl⟩
  have hemp : IsEmpty (((W₀ ⊓ W₁ : (N ⊗ Δ[1]).Subcomplex) : SSet.{u}) _⦋0⦌) := by
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨w, ⟨x, hx⟩, ⟨y, hy⟩⟩ := w
    have h01 : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm 1 :=
      (congrArg Prod.snd ((ι₀_app_zero x).symm.trans (hx.trans
        (hy.symm.trans (ι₁_app_zero y)))))
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)
  let θ : ((W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ N :=
    bsq.isPushout.desc (W₀.ι ≫ fst _ _ ≫ f ≫ sq₀.lift) (W₁.ι ≫ fst _ _)
      (hom_ext_of_isEmpty_vertex _ _)
  have hθ₀ : Subcomplex.homOfLE bsq.le₂₄ ≫ θ = W₀.ι ≫ fst _ _ ≫ f ≫ sq₀.lift :=
    bsq.isPushout.inl_desc _ _ _
  have hθ₁ : Subcomplex.homOfLE bsq.le₃₄ ≫ θ = W₁.ι ≫ fst _ _ :=
    bsq.isPushout.inr_desc _ _ _
  have sq₁ : CommSq θ (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι f (fst _ _ ≫ f) := ⟨by
    apply bsq.isPushout.hom_ext
    · rw [reassoc_of% hθ₀, hg, Category.comp_id]
      rfl
    · rw [reassoc_of% hθ₁]
      rfl⟩
  have := hmono _ (MorphismProperty.monomorphisms.infer_property
    (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι)
  have e₀ : (ι₀ : N ⟶ N ⊗ Δ[1]) = (Subcomplex.toRange ι₀ ≫ Subcomplex.homOfLE bsq.le₂₄) ≫
      (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι := rfl
  have e₁ : (ι₁ : N ⟶ N ⊗ Δ[1]) = (Subcomplex.toRange ι₁ ≫ Subcomplex.homOfLE bsq.le₃₄) ≫
      (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι := rfl
  refine ⟨sq₀.lift, hg, ⟨homotopyMk sq₁.lift ?_ ?_⟩⟩
  · rw [e₀, Category.assoc, sq₁.fac_left, Category.assoc, hθ₀]
    change ι₀ ≫ fst _ _ ≫ f ≫ sq₀.lift = _
    rw [ι₀_fst_assoc]
  · rw [e₁, Category.assoc, sq₁.fac_left, Category.assoc, hθ₁]
    change ι₁ ≫ fst _ _ = _
    rw [ι₁_fst]

/-- A map with the right lifting property against the boundary inclusions `∂Δ[n] ⟶ Δ[n]` is a
homotopy equivalence. -/
theorem isHomotopyEquivalence_of_hasLiftingProperty_boundary {N M : SSet.{u}} (f : N ⟶ M)
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f) :
    IsHomotopyEquivalence f := by
  obtain ⟨g, hg, h⟩ := exists_section_of_hasLiftingProperty_boundary f hf
  exact ⟨g, h, ⟨homotopyMk (fst _ _ ≫ 𝟙 _) (by rw [hg, Category.comp_id, ι₀_fst])
    (by rw [Category.comp_id, ι₁_fst])⟩⟩

end InfinityCat
