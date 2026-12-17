/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:29:57 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardMultiplication
public import CatLib.FusionCategory.Morita.NonzeroProduct

/-! # Nonvanishing for Brauer–Picard multiplications

Even before choosing associators, every piece `M_g` is nonzero and
`M_g × M_h → M_(g*h)` sends a pair of nonzero objects to a nonzero object.
See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
namespace CatLib.PicardMultiplication
open CategoryTheory Limits
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- Every component `M_g` of a Brauer–Picard multiplication is nonzero. -/
theorem exists_nonzero (g : G) : ∃ m : (P.piece g).carrier, ¬ IsZero m :=
  (P.hasInverse g).exists_nonzero

/-- The degree-`g*h` product of nonzero homogeneous objects is nonzero. -/
theorem not_isZero {g h : G} {m : (P.piece g).carrier} {n : (P.piece h).carrier}
    (hm : ¬ IsZero m) (hn : ¬ IsZero n) :
    ¬ IsZero ((P.product g h).tensor.obj.toFunctor.obj (m,n)) :=
  (P.product g h).not_isZero (P.hasInverse g) (P.hasInverse h) (P.hasInverse (g*h)) hm hn

/-- The homogeneous product `m ⊠ n` is zero exactly when `m = 0` or `n = 0`. -/
theorem isZero_iff {g h : G} {m : (P.piece g).carrier} {n : (P.piece h).carrier} :
    IsZero ((P.product g h).tensor.obj.toFunctor.obj (m,n)) ↔ IsZero m ∨ IsZero n :=
  (P.product g h).isZero_iff (P.hasInverse g) (P.hasInverse h) (P.hasInverse (g*h))

end CatLib.PicardMultiplication
