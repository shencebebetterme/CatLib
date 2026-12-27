/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:17:15 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.TensorCategory.Deequivariantization.DescentComparison
public import CatLib.TensorCategory.Crossed.CrossedEquivalence
public import CatLib.TensorCategory.Crossed.TwistedLocalTransport
public import CatLib.TensorCategory.Crossed.TannakianRecovery

/-! # Functoriality of de-equivariantization for marked braided functors

A braided functor preserving the two algebras and intertwining
their actions induces a braided crossed functor. This applies to
arbitrary twisted-local presentations of the two crossed categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra

open CategoryTheory MonoidalCategory BraidedCategory RightModules CategoricalGroupAction
open CrossedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (k : Type*) [Field k] [IsAlgClosed k] {C D G : Type*} [Group G]
    [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Category* D] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Linear k]
    (A : Mon C) (B : Mon D) (etA : IsConnectedEtaleAlgebraObject k A.X)
    (etB : IsConnectedEtaleAlgebraObject k B.X) (ρ : G →* End A) (σ : G →* End B)
    (j : B ≅ F.mapMon.obj A)
    (h : ∀ g, actHom B σ g ≫ j.hom.hom = j.hom.hom ≫ F.map (actHom A ρ g))

local notation "L" => RightModules A.X
local notation "R" => RightModules B.X

/-- Relative tensor product base change for any marked braided tensor
functor. Exactness follows from semisimplicity of the source. -/
def crossedBaseChange [F.Additive] :
    letI := etA.1.1
    letI := fusion k A.X etA
    letI := SimpleClass.fintype k L
    letI : CentralMonObj A.X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := GaloisAlgebra.action A ρ
    letI : RigidCategory L := (fusion k A.X etA).rigid
    letI : TensorGroupAction k G L := tensorAction k A ρ
    letI := etB.1.1
    letI := fusion k B.X etB
    letI := SimpleClass.fintype k R
    letI : CentralMonObj B.X := braidedCentralMonObj B
    letI : IsCentralAction B σ := ⟨fun g X => braiding_naturality_left (actHom B σ g) X⟩
    letI := GaloisAlgebra.action B σ
    letI : RigidCategory R := (fusion k B.X etB).rigid
    letI : TensorGroupAction k G R := tensorAction k B σ
    ∀ {γ : FusionGrading k L G} {τ : FusionGrading k R G}
      (b : CrossedBraiding γ) (d : CrossedBraiding τ),
      (∀ g M, γ.component k L g M ↔ IsTwistedLocal A ρ g M) →
      (∀ g M, τ.component k R g M ↔ IsTwistedLocal B σ g M) →
      (∀ g M N (m : γ.component k L g M), tensorQuotient M N ≫ (b.cross m N).hom.f =
        (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M) →
      (∀ g M N (m : τ.component k R g M), tensorQuotient M N ≫ (d.cross m N).hom.f =
        (β_ M.A N.A).hom ≫ tensorQuotient ((twist B σ g).obj N) M) →
      CrossedFunctor b d := by
  let := etA.1.1
  let := fusion k A.X etA
  let := SimpleClass.fintype k L
  let : CentralMonObj A.X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := GaloisAlgebra.action A ρ
  let : RigidCategory L := (fusion k A.X etA).rigid
  let : TensorGroupAction k G L := tensorAction k A ρ
  let := etB.1.1
  let := fusion k B.X etB
  let := SimpleClass.fintype k R
  let : CentralMonObj B.X := braidedCentralMonObj B
  let : IsCentralAction B σ := ⟨fun g X => braiding_naturality_left (actHom B σ g) X⟩
  let := GaloisAlgebra.action B σ
  let : RigidCategory R := (fusion k B.X etB).rigid
  let : TensorGroupAction k G R := tensorAction k B σ
  intro γ τ b d c₁ c₂ q₁ q₂
  let e := braidedBaseChange (F := F) j
  have eq : e.Intertwines ρ σ := h
  let : Limits.PreservesFiniteColimits F := (Semisimple.exact_of_semisimple
    (IsMultifusionCategory.semisimple k) F).2
  let J := e.equivariantFunctor ρ σ eq
  let : J.toFunctor.Monoidal := CentralMonObj.BaseChange.monoidal e
  let : J.toFunctor.Linear k := CentralMonObj.BaseChange.linear e k
  have comp {M : L} {g : G} (m : γ.component k L g M) :
      τ.component k R g (J.toFunctor.obj M) :=
    (c₂ _ _).mpr (isTwistedLocal_map e ρ σ eq ((c₁ _ _).mp m))
  exact {
    toModuleFunctor := J
    additive := e.additive
    kLinear := ‹J.toFunctor.Linear k›
    monoidal := ‹J.toFunctor.Monoidal›
    lineator := by exact e.lineator_monoidal ρ σ eq
    component := comp
    cross := fun {M g} m N => crossing_map e ρ σ eq g M N
      (b.cross m N).hom (d.cross (comp m) (J.toFunctor.obj N)).hom
      (q₁ g M N m) (q₂ g _ _ (comp m)) }

include h in
/-- An equivalence on the ambient categories gives a crossed equivalence. -/
theorem crossed_equivalence_of_baseChange [F.IsEquivalence] :
    letI := etA.1.1
    letI := fusion k A.X etA
    letI := SimpleClass.fintype k L
    letI : CentralMonObj A.X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := GaloisAlgebra.action A ρ
    letI : RigidCategory L := (fusion k A.X etA).rigid
    letI : TensorGroupAction k G L := tensorAction k A ρ
    letI := etB.1.1
    letI := fusion k B.X etB
    letI := SimpleClass.fintype k R
    letI : CentralMonObj B.X := braidedCentralMonObj B
    letI : IsCentralAction B σ := ⟨fun g X => braiding_naturality_left (actHom B σ g) X⟩
    letI := GaloisAlgebra.action B σ
    letI : RigidCategory R := (fusion k B.X etB).rigid
    letI : TensorGroupAction k G R := tensorAction k B σ
    ∀ {γ : FusionGrading k L G} {τ : FusionGrading k R G}
      (b : CrossedBraiding γ) (d : CrossedBraiding τ),
      (∀ g M, γ.component k L g M ↔ IsTwistedLocal A ρ g M) →
      (∀ g M, τ.component k R g M ↔ IsTwistedLocal B σ g M) →
      (∀ g M N (m : γ.component k L g M), tensorQuotient M N ≫ (b.cross m N).hom.f =
        (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M) →
      (∀ g M N (m : τ.component k R g M), tensorQuotient M N ≫ (d.cross m N).hom.f =
        (β_ M.A N.A).hom ≫ tensorQuotient ((twist B σ g).obj N) M) →
      Nonempty (CrossedEquivalence b d) := by
  let := etA.1.1
  let := fusion k A.X etA
  let := SimpleClass.fintype k L
  let : CentralMonObj A.X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := GaloisAlgebra.action A ρ
  let : RigidCategory L := (fusion k A.X etA).rigid
  let : TensorGroupAction k G L := tensorAction k A ρ
  let := etB.1.1
  let := fusion k B.X etB
  let := SimpleClass.fintype k R
  let : CentralMonObj B.X := braidedCentralMonObj B
  let : IsCentralAction B σ := ⟨fun g X => braiding_naturality_left (actHom B σ g) X⟩
  let := GaloisAlgebra.action B σ
  let : RigidCategory R := (fusion k B.X etB).rigid
  let : TensorGroupAction k G R := tensorAction k B σ
  intro γ τ b d c₁ c₂ q₁ q₂
  let e := braidedBaseChange (F := F) j
  have eq : e.Intertwines ρ σ := h
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  exact ⟨{ crossedBaseChange k F A B etA etB ρ σ j h b d c₁ c₂ q₁ q₂ with
    isEquivalence := (e.equivariantEquivalence ρ σ eq).isEquivalence }⟩

end CatLib.GaloisAlgebra
