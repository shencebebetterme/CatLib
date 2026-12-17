/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:07:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SymmetricSummand
public import CatLib.FusionCategory.Symmetric.FreeSummandsOver

/-! # Symmetric powers and a free unit summand

In a symmetric fusion category the obstruction from EGNO 9.10.8 is
complete. If the even part vanishes, the Koszul correction turns the
symmetric powers into exterior powers of a positive object. Otherwise
the neutral category supplies a connected étale splitting algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

namespace Parity
variable (p : Parity C)

omit [IsAlgClosed k] in
/-- On a purely odd parameter the Koszul twist negates the crossing. -/
theorem crossing_odd (X : C) (e : p.app X = -𝟙 X) :
    (letI := p.koszul k; (tensorCrossing X).neg) = tensorCrossing X := by
  have h : p.cross k X X = -(β_ X X).hom := by
    have he : even k (p.app X) = 0 := by rw [even, e, add_neg_cancel, smul_zero]
    have ho := even_add_odd k (p.app X)
    rw [he,zero_add] at ho
    rw [cross, sign, he, ho, e]
    have neg : X ◁ (-𝟙 X) = -(X ◁ 𝟙 X) := (tensorLeft X).map_neg (f := 𝟙 X)
    rw [id_tensorHom, neg, whiskerLeft_id, tensorHom_id]; simp
  suffices eq : (letI := p.koszul k; (tensorCrossing X).neg.swap) = (tensorCrossing X).swap by
    generalize (letI := p.koszul k; (tensorCrossing X).neg) = a at *
    generalize tensorCrossing X = b at *
    cases a
    cases b
    congr
  funext V
  change -((α_ V X X).hom ≫ V ◁ p.cross k X X ≫ (α_ V X X).inv) = rightSwap X V
  rw [h]
  have neg : V ◁ (-(β_ X X).hom) = -(V ◁ (β_ X X).hom) := (tensorLeft V).map_neg (f := (β_ X X).hom)
  rw [neg, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
  rfl

/-- A purely odd object has a vanishing symmetric power. -/
theorem symmetrizer_zero_of_odd (pos : letI := p.koszul k; IsPositiveSymmetricOver k C)
    (X : C) (e : p.app X = -𝟙 X) : ∃ n, symmetrizer k X n = 0 := by
  obtain ⟨n,d,_⟩ := (letI := p.koszul k; IsPositiveSymmetricOver.dimensions pos X)
  refine ⟨n+1,?_⟩
  rw [symmetrizer, ← p.crossing_odd k X e]
  let := p.koszul k
  exact IsPositiveSymmetricOver.antisymmetrizer_eq_zero pos X d (Nat.lt_succ_self _)

end Parity

/-- EGNO 9.10.8 in a fusion category, including relative module categories
which are themselves fusion. A connected étale extension suffices here. -/
theorem symmetrizer_ne_zero_iff_etale_split (X : C) :
    (∀ n, symmetrizer k X n ≠ 0) ↔
      ∃ (A : C) (_ : MonObj A) (_ : IsConnectedEtaleAlgebraObject k A),
        Nonempty (Retract ((rightModuleMonad A).free.obj (𝟙_ C)) ((rightModuleMonad A).free.obj X)) := by
  constructor
  · intro hs
    let := SimpleClass.fintype k C
    obtain ⟨p,hp⟩ := exists_positive_symmetry_over k C
    obtain ⟨Y,i,r,ir,ri,hy⟩ := p.even_part k X
    have nz : ¬ IsZero Y := by
      intro z
      have e : p.app X = -𝟙 X := by
        rw [z.eq_of_tgt r 0, zero_comp, Parity.even] at ri
        have t := congrArg ((2 : k) • ·) ri
        rw [smul_zero, smul_inv_smul₀ two_ne_zero] at t
        exact eq_neg_of_add_eq_zero_right t.symm
      obtain ⟨n, hn⟩ := p.symmetrizer_zero_of_odd k hp X e
      exact hs n hn
    let S := (p.grading k).neutralClasses
    let V : S.Category := ⟨Y,hy⟩
    have pos := p.neutral_isTannakian_over k hp
    have nv : ¬ IsZero V := fun h => nz (S.property.ι.map_isZero h)
    obtain ⟨n,hn,dim,_⟩ := (isTannakian_iff_positive_over.mp pos).exists_dim_pos V nv
    obtain ⟨A,m,et,N,⟨a⟩⟩ := pos.split_retract k S.property.ι S.property.fullyFaithfulι V X
      i r ir dim (show 1 ≤ n from hn)
    let b := a ≪≫ biprod.mapIso (biproductUniqueIso _) (Iso.refl N)
    exact ⟨A,m,et,⟨⟨biprod.inl ≫ b.inv, b.hom ≫ biprod.fst, by simp⟩⟩⟩
  · rintro ⟨A,m,et,⟨r⟩⟩
    let := et.1.1
    let := LocalModules.braidedFusion k A et
    let := (LocalModules.braidedFusion k A et).rigid
    let F := LocalModules.symmetricFree A
    let : F.Additive := ⟨by
      intro V W f g
      apply ObjectProperty.hom_ext
      apply Monad.Algebra.Hom.ext
      change (f + g) ▷ A = f ▷ A + g ▷ A
      simp⟩
    let t : Retract (F.obj (𝟙_ C)) (F.obj X) :=
      ⟨ObjectProperty.homMk r.i, ObjectProperty.homMk r.r, ObjectProperty.hom_ext _ r.retract⟩
    have : Simple (𝟙_ (LocalModules A)) := FusionCategory.simpleUnit k
    exact AlternatingPower.symmetrizer_ne_zero_after_split k F X (Simple.not_isZero _)
      ((Retract.ofIso (Functor.Monoidal.εIso F)).trans t)

end CatLib