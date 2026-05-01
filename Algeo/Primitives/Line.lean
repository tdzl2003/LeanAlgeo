import Mathlib.Data.Real.Basic
import Algeo.Primitives.Point

namespace Algeo
  structure Line where
    base: Point
    dir: NZPoint

  namespace Line
    noncomputable def mkFromPoint(p1 p2: Point)(hne: p1 ≠ p2): Line :=
      ⟨p1, Point.ne_sub hne⟩

  end Line

  structure Ray where
    base: Point
    dir: NZPoint

  namespace Ray

    noncomputable def mkFromPoint(p1 p2: Point)(hne: p1 ≠ p2): Ray :=
      ⟨p1, Point.ne_sub hne⟩

    noncomputable def mkExtended(p1 p2: Point)(hne: p1 ≠ p2): Ray :=
      ⟨p2, Point.ne_sub hne⟩
  end Ray
end Algeo
