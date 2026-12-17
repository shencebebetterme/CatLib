/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:16:36 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.DavydovYetter
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.MultifusionMaschke

/-! # Cohomological Ocneanu rigidity

The tensor unit of `Z(C)` is injective in characteristic zero. Thus
`𝟙 → I_C(𝟙)` splits in the center. Pushing its retraction through `F`
contracts the augmented relative cobar resolution *in* `Z(F)`. This
produces a primitive for each positive-degree cocycle with coefficients.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.27,
and Gainutdinov, Haferkamp and Schweigert, *Davydov–Yetter cohomology,
comonads and Ocneanu rigidity*, Corollary 3.18.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [MultifusionCategory k C]

/-- The adjunction unit `Z → I_C(U Z)` splits centrally for every `Z ∈ Z(C)`. -/
theorem FusionCategory.centralInductionUnit_split [CharZero k] (Z : Center C) :
    IsSplitMono ((FusionCategory.centralInductionAdjunction k C).unit.app Z) := by
  let : Injective Z := FusionCenter.injective_of_multifusion k Z
  let : Injective ((𝟭 (Center C)).obj Z) := inferInstanceAs (Injective Z)
  exact IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) _, Injective.comp_factorThru ..⟩

namespace DavydovYetter
variable {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
local notation "Z" => RelativeCenter F
local notation "a" => FusionCategory.centralInductionAdjunction k C

/-- Push a central splitting through `F`. This criterion also applies in
positive characteristic when the induction unit splits. -/
theorem coaugmentation_split [IsSplitMono ((a).unit.app (𝟙_ (Center C)))] : IsSplitMono (coaugmentation k F) := by
  unfold coaugmentation
  infer_instance

variable [Preadditive D] [MonoidalPreadditive D]

/-- A retraction of `𝟙 → I_C(𝟙)` gives an explicit contracting homotopy
before applying `Hom(P,−)`. -/
def contraction [IsSplitMono ((a).unit.app (𝟙_ (Center C)))] : Cobar.Splitting (point k F) (𝟭 Z) := by
  letI := coaugmentation_split k F
  exact Cobar.tensorSplitting _ (retraction (coaugmentation k F)) (IsSplitMono.id _)

variable [Linear k D] [MonoidalLinear k D]

/-- A split central induction unit forces `Hⁿ_DY(F,P,Q) = 0` for `n > 0`. -/
theorem vanishing_of_split [IsSplitMono ((a).unit.app (𝟙_ (Center C)))] (P Q : Z) {n : ℕ} (hn : 0 < n) :
    IsZero (withCoefficients k F P Q n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (contraction k F).isZero_cohomology k P Q m

variable [CharZero k]

omit [Linear k D] [MonoidalLinear k D] in
/-- In characteristic zero, a closed cochain `f` has primitive `f ≫ h`
in every positive degree, where `h` is the central contraction. -/
theorem exists_primitive (P Q : Z) (n : ℕ) (f : P ⟶ Cobar.term (step k F) Q (n+2))
    (closed : f ≫ Cobar.d Q (point k F) (n+2) = 0) :
    ∃ g : P ⟶ Cobar.term (step k F) Q (n+1), g ≫ Cobar.d Q (point k F) (n+1) = f := by
  let := FusionCategory.centralInductionUnit_split k (𝟙_ (Center C))
  let s := contraction k F
  exact ⟨_, s.primitive (n+1) f closed⟩

/-- Ocneanu rigidity with coefficients, `Hⁿ_DY(F,P,Q) = 0` for `n > 0`. -/
theorem ocneanu_withCoefficients (P Q : Z) {n : ℕ} (hn : 0 < n) :
    IsZero (withCoefficients k F P Q n) := by
  let := FusionCategory.centralInductionUnit_split k (𝟙_ (Center C))
  exact vanishing_of_split k F P Q hn

/-- The deformation cohomology of the tensor functor `F` vanishes in
positive degrees. In particular `H²_DY(F) = 0`. -/
theorem ocneanu {n : ℕ} (hn : 0 < n) : IsZero (cohomology k F n) :=
  ocneanu_withCoefficients k F _ _ hn

end DavydovYetter

/-- Cohomological Ocneanu rigidity for a fusion category. Its associator
deformation group `H³_DY(𝟭 C)` vanishes, as do all higher groups. -/
theorem ocneanuRigidity [CharZero k] (C : Type*) [Category* C] [MultifusionCategory k C]
    {n : ℕ} (hn : 0 < n) : IsZero (DavydovYetter.cohomology k (𝟭 C) n) :=
  DavydovYetter.ocneanu k (𝟭 C) hn

end CatLib
