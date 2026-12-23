/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:37:44 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Properties

/-! # Precomposing the two embeddings with tensor equivalences -/

@[expose] public section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A B C X Y : Type*}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} X] [Category.{u} Y]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [FiniteTensorCategory k X] [FiniteTensorCategory k Y]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

omit [IsAlgClosed k] [i.Full] in
theorem relabel_tensor (E : X ≌ A) [E.functor.Monoidal] [E.functor.Additive]
    [E.functor.Linear k] : IsTensorFunctor k (E.functor ⋙ i) := by
  let := TensorFunctor.limits k (F:=i)
  let := TensorFunctor.colimits k (F:=i)
  exact { exactSeq := fun _ h => h.map_of_exact _ }

/-- Changing both endpoint presentations preserves an exact factorization. -/
theorem Exact.relabel (t : Exact (k:=k) i j) (E : X ≌ A) (G : Y ≌ C)
    [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear k]
    [G.functor.Monoidal] [G.functor.Additive] [G.functor.Linear k] :
    letI := relabel_tensor (k:=k) (i:=i) E
    letI := relabel_tensor (k:=k) (i:=j) G
    Exact (k:=k) (E.functor ⋙ i) (G.functor ⋙ j) := by
  let := relabel_tensor (k:=k) (i:=i) E
  let := relabel_tensor (k:=k) (i:=j) G
  constructor
  · rintro Z ⟨a,u⟩ ⟨b,v⟩
    exact t.disjoint Z ⟨E.functor.obj a,u⟩ ⟨G.functor.obj b,v⟩
  · intro P hp Q hq Z
    let : Projective (E.functor.obj P) := (E.map_projective_iff P).mpr hp
    let : Projective (G.functor.obj Q) := (G.map_projective_iff Q).mpr hq
    exact t.exact (E.functor.obj P) (G.functor.obj Q) Z
  · intro z
    obtain ⟨a,c,_,_,⟨v⟩⟩ := t.decompose z.rep
    let w := v ≪≫ (i.mapIso (E.counitIso.app a).symm ⊗ᵢ j.mapIso (G.counitIso.app c).symm)
    exact ⟨E.inverse.obj a,G.inverse.obj c,z.rep,w.hom,𝟙 _,inferInstance,inferInstance⟩

end CatLib.FiniteFactorization
