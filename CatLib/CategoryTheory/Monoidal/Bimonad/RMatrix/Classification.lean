/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:02:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Reverse

/-! # R-matrices classify braidings on the category of algebras -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

namespace Exchange

def Invertible (R : Exchange T) := ∃ S : Exchange T, R.Inverse S ∧ S.Inverse R

omit [IsBimonad T] in
theorem invertible_iff (R : Exchange T) :
    R.Invertible ↔ ∀ M N : T.Algebra, IsIso (R.sharp.app M N) := by
  constructor
  · rintro ⟨S,h,k⟩ M N
    exact ⟨⟨S.sharp.app N M,(R.inverse_iff S).mp h M N,(S.inverse_iff R).mp k N M⟩⟩
  · intro h
    let r : ModuleExchange T :=
      { app := fun M N => inv (R.sharp.app N M)
        natural := by
          intro M N P Q f g
          apply (cancel_mono (R.sharp.app Q N)).mp
          rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.assoc,
            R.sharp.natural g f,IsIso.inv_hom_id_assoc] }
    refine ⟨r.flat,(R.inverse_iff _).mpr ?_,(r.flat.inverse_iff _).mpr ?_⟩
    · rw [r.flat_sharp]
      exact fun M N => IsIso.hom_inv_id (R.sharp.app M N)
    · rw [r.flat_sharp]
      exact fun M N => IsIso.inv_hom_id (R.sharp.app N M)

end Exchange

/-- Convolution invertibility and equations (55), (56) and (57). -/
structure RMatrix (T : Monad C) [IsBimonad T] where
  R : Exchange T
  invertible : R.Invertible
  linear : R.Linear
  reverse : R.Reverse
  forward : R.Forward

namespace RMatrix

variable (r : RMatrix T)

def crossing (M N : T.Algebra) : M ⊗ N ⟶ N ⊗ M :=
  ⟨r.R.sharp.app M N,(r.R.linear_iff.mp r.linear) M N⟩

instance (M N : T.Algebra) : IsIso (r.crossing M N) := by
  let _ : IsIso (r.crossing M N).f := (r.R.invertible_iff.mp r.invertible) M N
  exact T.algebra_iso_of_iso (r.crossing M N)

@[instance_reducible]
noncomputable def braiding : BraidedCategory T.Algebra where
  braiding M N := asIso (r.crossing M N)
  braiding_naturality_right M {N P} f := by
    apply T.forget.map_injective
    have e := r.R.sharp.natural (𝟙 M) f
    simpa only [Monad.Algebra.id_f,id_tensorHom,tensorHom_id] using! e
  braiding_naturality_left f N := by
    apply T.forget.map_injective
    have e := r.R.sharp.natural f (𝟙 N)
    simpa only [Monad.Algebra.id_f,id_tensorHom,tensorHom_id] using! e
  hexagon_forward M N P := by
    apply T.forget.map_injective
    exact (r.R.forward_iff.mp r.forward) M N P
  hexagon_reverse M N P := by
    apply T.forget.map_injective
    exact (r.R.reverse_iff.mp r.reverse) M N P

def family (b : BraidedCategory T.Algebra) : ModuleExchange T where
  app M N := (b.braiding M N).hom.f
  natural f g := congrArg T.forget.map (BraidedCategory.braiding_naturality f g)

def ofBraiding (b : BraidedCategory T.Algebra) : RMatrix T where
  R := (family b).flat
  invertible := by
    rw [Exchange.invertible_iff,ModuleExchange.flat_sharp]
    exact fun M N => T.forget.map_isIso (b.braiding M N).hom
  linear := by
    rw [Exchange.linear_iff,ModuleExchange.flat_sharp]
    exact fun M N => (b.braiding M N).hom.h
  reverse := by
    rw [Exchange.reverse_iff,Exchange.ReverseModule,ModuleExchange.flat_sharp]
    exact fun M N P => congrArg T.forget.map (b.hexagon_reverse M N P)
  forward := by
    rw [Exchange.forward_iff,Exchange.ForwardModule,ModuleExchange.flat_sharp]
    exact fun M N P => congrArg T.forget.map (b.hexagon_forward M N P)

theorem braiding_ext {b c : BraidedCategory T.Algebra} (e : family b = family c) : b = c := by
  have h : b.braiding = c.braiding := by
    funext M N
    apply Iso.ext
    apply T.forget.map_injective
    exact congrArg (fun t => t.app M N) e
  cases b
  cases c
  congr

/-- Theorem 8.5, for any bimonad. -/
noncomputable def classification (T : Monad C) [IsBimonad T] : RMatrix T ≃ BraidedCategory T.Algebra where
  toFun r := r.braiding
  invFun := ofBraiding
  left_inv r := by
    have h : (ofBraiding r.braiding).R = r.R := r.R.sharp_flat
    generalize ofBraiding r.braiding = p at *
    cases r
    cases p
    congr
  right_inv b := braiding_ext (ModuleExchange.flat_sharp (family b))

end RMatrix
end CatLib.Bimonad
