/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:03:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Hopf
public import CatLib.CategoryTheory.Monoidal.Bimonad.FusionRigidity
public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Classification
public import CatLib.CategoryTheory.Monad.HopfMonad

/-! # Two descriptions of a Hopf monad

CatLib bundles the comonoidal structure with the bimonad laws and uses
the two antipodes. The other description fixes the comonoidal structure
and asks that both fusion maps be invertible. Compare the two, including
the actual monoidal structure induced on algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (T : Monad C)

section Bundled
variable [b : IsBimonad T]

theorem oplaxLaws : T.IsBimonad where
  unit_δ := b.unit_tensor
  unit_counit := b.unit_one
  mul_δ := b.mul_tensor
  mul_counit := b.mul_one

theorem isHopfMonad_iff_fusion :
    T.IsHopfMonad ↔ LeftFusionInvertible T ∧ RightFusionInvertible T :=
  ⟨fun h => ⟨h.isIso_leftFusion, h.isIso_rightFusion⟩,
    fun h => { oplaxLaws T with isIso_leftFusion := h.1, isIso_rightFusion := h.2 }⟩

theorem isHopfMonad_iff [RigidCategory C] : T.IsHopfMonad ↔ Hopf T := by
  rw [isHopfMonad_iff_fusion, Hopf, left_unary_iff, right_unary_iff]

end Bundled

section Oplax
variable [T.toFunctor.OplaxMonoidal] [b : T.IsBimonad]

/-- Retain the given tensorator, without installing a second global instance. -/
@[instance_reducible] def ofOplax : IsBimonad T where
  toOplaxMonoidal := inferInstance
  unit_tensor := b.unit_δ
  unit_one := b.unit_counit
  mul_tensor := b.mul_δ
  mul_one := b.mul_counit

/-- Whiskering by identities accounts for the only difference in the data. -/
theorem monoidal_ofOplax :
    letI := ofOplax T
    monoidal T = Monad.Algebra.monoidalCategory (T := T) := by
  let := ofOplax T
  change @monoidal _ _ _ T (ofOplax T) = _
  unfold monoidal Monoidal.induced Monad.Algebra.monoidalCategory
  congr 1
  unfold tensorStruct
  congr 1
  · funext M N P f
    exact Monad.Algebra.Hom.ext (id_tensorHom M.A f.f).symm
  · funext M N f P
    exact Monad.Algebra.Hom.ext (tensorHom_id f.f P.A).symm

end Oplax

theorem hopf_ofOplax [T.toFunctor.OplaxMonoidal] [RigidCategory C] [h : T.IsHopfMonad] :
    letI := ofOplax T
    Hopf T := by
  let := ofOplax T
  exact (isHopfMonad_iff T).mp h

/-- Extensionality for simultaneous transport of a monad and its bimonad structure.
Only the five pieces of data need to be compared. -/
theorem bundled_ext {S T : Monad C} (b : IsBimonad S) (c : IsBimonad T)
    (hf : S.toFunctor = T.toFunctor) (hu : HEq S.η.app T.η.app) (hm : HEq S.μ.app T.μ.app)
    (hd : HEq b.δ c.δ) (he : HEq b.η c.η) :
    (⟨S,b⟩ : Σ V : Monad C, IsBimonad V) = ⟨T,c⟩ := by
  obtain ⟨F, u, m, _⟩ := S
  obtain ⟨G, v, n, _⟩ := T
  change F = G at hf
  subst G
  have eu : u = v := NatTrans.ext (eq_of_heq hu)
  have em : m = n := NatTrans.ext (eq_of_heq hm)
  subst v n
  cases b with
  | @mk p =>
    cases c with
    | @mk q =>
      have e : p = q := by
        cases p
        cases q
        congr 1
        · exact eq_of_heq he
        · exact eq_of_heq hd
      subst q
      rfl

end CatLib.Bimonad
