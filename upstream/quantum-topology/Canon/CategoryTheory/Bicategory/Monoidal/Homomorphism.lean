/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The cells of monoidal homomorphisms and transformations, considered without their axioms.
-/
public import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism

@[expose] public section
/-! # Cells of monoidal homomorphisms and transformations -/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}

/-- The cells `(χ, ι, ω, γ, δ)` of a monoidal homomorphism on a homomorphism of bicategories,
with the naturality of `ω`, `γ`, `δ`; the axioms (HTA1), (HTA2) are not imposed.

Convention: this is only the record of the cells of a monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `MonoidalHomomorphism`; by `MonoidalHomomorphism.ofData` that is such a record satisfying (HTA1) and (HTA2). -/
structure MonoidalHomomorphismData (U : TensorUnit S) (U' : TensorUnit S') extends
    Pseudofunctor M M' where
  /-- The tensor comparison `χ`. -/
  χ : Bicategory.Equivalence ((toPseudofunctor.prod toPseudofunctor).comp S'.tensor)
    (S.tensor.comp toPseudofunctor)
  /-- The unit comparison `ι`. -/
  ι : Bicategory.Equivalence U'.unit (obj U.unit)
  /-- The associativity cell `ω_{A,B,C}`. -/
  ω (A B C : M) : TensorComparison.AssocCell χ.hom A B C
  /-- `ω` is natural in `(A, B, C)`. -/
  ω_naturality : TensorComparison.AssocCellNatural χ.hom ω
  /-- The left unit cell `γ_A`. -/
  γ (A : M) : TensorComparison.LeftUnitCell χ.hom ι.hom A
  /-- `γ` is natural in `A`. -/
  γ_naturality : TensorComparison.LeftUnitCellNatural χ.hom ι.hom γ
  /-- The right unit cell `δ_A`. -/
  δ (A : M) : TensorComparison.RightUnitCell χ.hom ι.hom A
  /-- `δ` is natural in `A`. -/
  δ_naturality : TensorComparison.RightUnitCellNatural χ.hom ι.hom δ

variable {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron}

/-- The cells of a braided monoidal homomorphism: those of a monoidal homomorphism and the
braiding cell `u`, natural in its two objects; no axiom is imposed.

Convention: this is only the record of the cells of a braided monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `BraidedMonoidalHomomorphism`; by `BraidedMonoidalHomomorphism.ofData` that is such a record satisfying (HTA1), (HTA2), (BHA1) and (BHA2). -/
structure BraidedMonoidalHomomorphismData {U : TensorUnit S} {U' : TensorUnit S'}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'}
    (Br : BraidedMonoidalBicategory S π hπ U ν)
    (Br' : BraidedMonoidalBicategory S' π' hπ' U' ν') extends
    MonoidalHomomorphismData U U' where
  /-- The braiding cell `u_{A,B}`. -/
  u (A B : M) : TensorComparison.BraidingCell χ.hom Br Br' A B
  /-- `u` is natural in `(A, B)`. -/
  u_naturality : TensorComparison.BraidingCellNatural χ.hom u

/-- The cells of a braided monoidal homomorphism that satisfy (SHA1); the other axioms are not
imposed.

Convention: this is only the record of the cells of a sylleptic monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `SyllepticMonoidalBicategory.Homomorphism`; by its `ofData` that is such a record satisfying (HTA1), (HTA2), (BHA1) and (BHA2). -/
structure SyllepticMonoidalHomomorphismData {U : TensorUnit S} {U' : TensorUnit S'}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'}
    (Sy : SyllepticMonoidalBicategory S π hπ U ν)
    (Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν') extends
    BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory where
  /-- The axiom (SHA1). -/
  sha1 : TensorComparison.SyllepsisCompatible χ.hom u

/-- `SyllepticMonoidalHomomorphismData` between symmetric monoidal bicategories.

Convention: this is only the record of the cells of a symmetric monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `SymmetricMonoidalHomomorphism`, such a record satisfying (HTA1), (HTA2), (BHA1) and (BHA2). -/
abbrev SymmetricMonoidalHomomorphismData {U : TensorUnit S} {U' : TensorUnit S'}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'}
    (Sm : SymmetricMonoidalBicategory S π hπ U ν)
    (Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν') :=
  SyllepticMonoidalHomomorphismData Sm.toSyllepticMonoidalBicategory
    Sm'.toSyllepticMonoidalBicategory

/-- The comparison `eqToHom h ⊗ 1 ≅ eqToHom _`, from `tensorIdIso`. -/
def TensorAssociator.tensorEqToHomLeft (T : TensorAssociator M) {X X' : M} (h : X = X')
    (Z : M) : T.tensorHom (eqToHom h) (𝟙 Z) ≅ eqToHom (congrArg (T.tensorObj · Z) h) := by
  subst h; exact T.tensorIdIso X Z

/-- The comparison `1 ⊗ eqToHom h ≅ eqToHom _`, from `tensorIdIso`. -/
def TensorAssociator.tensorEqToHomRight (T : TensorAssociator M) (Z : M) {X X' : M}
    (h : X = X') : T.tensorHom (𝟙 Z) (eqToHom h) ≅ eqToHom (congrArg (T.tensorObj Z ·) h) := by
  subst h; exact T.tensorIdIso Z X

/-- A 1-cell transported along equalities of its source and target. -/
def transportHom : {X X' Y Y' : M} → X = X' → Y = Y' → (X ⟶ Y) → (X' ⟶ Y')
  | _, _, _, _, rfl, rfl, x => x

/-- The square formed by a 1-cell, its transport and the two equalities, filled by unitors. -/
def transportSquare : {X X' Y Y' : M} → (e : X = X') → (e' : Y = Y') → (x : X ⟶ Y) →
    (x ≫ eqToHom e' ≅ eqToHom e ≫ transportHom e e' x)
  | _, _, _, _, rfl, rfl, x => idNat x

/-- A square with two sides identified with equalities is a transport square if the remaining
1-cell is the transport of the opposite one and the 2-cell is `transportSquare`, conjugated by
the identifications. -/
def IsTransportSquare {X X' Y Y' : M} {x : X ⟶ Y} {y : X' ⟶ Y'} {c : X ⟶ X'} {c' : Y ⟶ Y'}
    (e : X = X') (e' : Y = Y') (ec : c ≅ eqToHom e) (ec' : c' ≅ eqToHom e')
    (n : x ≫ c' ≅ c ≫ y) : Prop :=
  ∃ h : y = transportHom e e' x,
    n = whiskerLeftIso x ec' ≪≫ transportSquare e e' x ≪≫ whiskerRightIso ec.symm _ ≪≫
      whiskerLeftIso c (eqToIso h.symm)

variable {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}

/-- The cells of a symmetric monoidal homomorphism are *strict* if the homomorphism is strict,
`χ` and `ι` are identities, and the naturality of `χ` and the cells `u`, `ω`, `γ`, `δ` are the
coherence cells (`IsTransportSquare`). The chosen inverses of `χ` and `ι` are not constrained;
they are then isomorphic to identities. -/
structure SymmetricMonoidalHomomorphismData.IsStrict
    (H : SymmetricMonoidalHomomorphismData Sm Sm') : Prop where
  /-- The unit comparisons of `H` are identities. -/
  mapId_eq (a : M) : ∃ h, H.mapId a = eqToIso h
  /-- The composition comparisons of `H` are identities. -/
  mapComp_eq {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : ∃ h, H.mapComp f g = eqToIso h
  /-- `H` preserves the tensor of objects. -/
  tensor_obj (A B : M) : S'.tensorObj (H.obj A) (H.obj B) = H.obj (S.tensorObj A B)
  /-- `χ_{A,B}` is the identity 1-cell. -/
  χ_app (A B : M) : H.χ.hom.app (A, B) = eqToHom (tensor_obj A B)
  /-- The naturality 2-cell of `χ` at `(f, g)` is canonical, so `H(f ⊗ g)` is `Hf ⊗ Hg`. -/
  χ_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    IsTransportSquare (tensor_obj A B) (tensor_obj A' B') (eqToIso (χ_app A B))
      (eqToIso (χ_app A' B')) (tensorComparisonNat H.χ.hom f g)
  /-- `H` preserves the unit object. -/
  unit_obj : U'.unit = H.obj U.unit
  /-- `ι` is the identity 1-cell. -/
  ι_hom : H.ι.hom = eqToHom unit_obj
  /-- `u_{A,B}` is canonical, so `H(b_{A,B})` is `b′_{HA,HB}`. -/
  u_eq (A B : M) : IsTransportSquare (tensor_obj A B) (tensor_obj B A) (eqToIso (χ_app A B))
    (eqToIso (χ_app B A)) (H.u A B)
  /-- `ω_{A,B,C}` is canonical, so `H(a_{A,B,C})` is `a′_{HA,HB,HC}`. -/
  ω_eq (A B C : M) : IsTransportSquare
    ((congrArg (S'.tensorObj · (H.obj C)) (tensor_obj A B)).trans
      (tensor_obj (S.tensorObj A B) C))
    ((congrArg (S'.tensorObj (H.obj A) ·) (tensor_obj B C)).trans
      (tensor_obj A (S.tensorObj B C)))
    (whiskerRightIso (S'.tensorHomIso (eqToIso (χ_app A B)) (Iso.refl _) ≪≫
        S'.tensorEqToHomLeft (tensor_obj A B) _) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app _ C)) ≪≫ (eqToHomTransIso _ _).symm)
    (whiskerRightIso (S'.tensorHomIso (Iso.refl _) (eqToIso (χ_app B C)) ≪≫
        S'.tensorEqToHomRight _ (tensor_obj B C)) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app A _)) ≪≫ (eqToHomTransIso _ _).symm)
    ((H.ω A B C).symm ≪≫ (α_ _ _ _).symm)
  /-- `γ_A` is canonical, so `H(l_A)` is `l′_{HA}`. -/
  γ_eq (A : M) : IsTransportSquare
    ((congrArg (S'.tensorObj · (H.obj A)) unit_obj).trans (tensor_obj U.unit A)) rfl
    (whiskerRightIso (S'.tensorHomIso (eqToIso ι_hom) (Iso.refl _) ≪≫
        S'.tensorEqToHomLeft unit_obj _) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app U.unit A)) ≪≫ (eqToHomTransIso _ _).symm)
    (eqToIso (eqToHom_refl _ _).symm)
    (ρ_ _ ≪≫ H.γ A ≪≫ (α_ _ _ _).symm)
  /-- `δ_A` is canonical, so `H(r_A)` is `r′_{HA}`. -/
  δ_eq (A : M) : IsTransportSquare
    ((congrArg (S'.tensorObj (H.obj A) ·) unit_obj).trans (tensor_obj A U.unit)) rfl
    (whiskerRightIso (S'.tensorHomIso (Iso.refl _) (eqToIso ι_hom) ≪≫
        S'.tensorEqToHomRight _ unit_obj) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app A U.unit)) ≪≫ (eqToHomTransIso _ _).symm)
    (eqToIso (eqToHom_refl _ _).symm)
    (ρ_ _ ≪≫ (H.δ A).symm ≪≫ (α_ _ _ _).symm)

namespace MonoidalHomomorphismData

variable (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')

/-- The mate `ω*` of `ω` under the adjoint equivalences of the associators. -/
def ωStar (A B C : M) :
    S'.tensorHom (𝟙 (H.obj A)) (H.χ.hom.app (B, C)) ≫ H.χ.hom.app (A, S.tensorObj B C) ≫
        H.map (S.assocInvApp A B C) ≅
      S'.assocInvApp (H.obj A) (H.obj B) (H.obj C) ≫
        S'.tensorHom (H.χ.hom.app (A, B)) (𝟙 (H.obj C)) ≫ H.χ.hom.app (S.tensorObj A B, C) :=
  TensorComparison.ωStar H.χ.hom H.ω A B C

end MonoidalHomomorphismData

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

variable
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

variable
  {Sy : SyllepticMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Sy' : SyllepticMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

end CategoryTheory.Bicategory
