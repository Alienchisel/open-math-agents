import MO239499Descent337
import MO239499Rows01
import MO239499Rows02
import MO239499Rows03
import MO239499Rows04
import MO239499Rows05
import MO239499Rows06
import MO239499Rows07
import MO239499Rows08
import MO239499Rows09
import MO239499Rows10
import MO239499Rows11
import Mathlib.Data.Set.Card

/-!
# MO 239499 · Four pairs below 463

Alienchisel · 1 January 2027 UTC · Partial result for mo-239499.R3.H1.R1.H1.
On ordinarybob’s R3 refined by 1-13rm0d. This file links the complete
interval cover to the rational quotient, excludes product 337 and
uses the normalized and exceptional-case interfaces of MO239499Five.

The main theorems are MO239499.Retro.After337.four_or_bound_unconditional
and MO239499.Retro.After337.exceptional_four_unconditional.
-/

-- Interval joins, in strictly descending order of endpoints.

-- Block118299At337.lean
noncomputable section
namespace MO239499.At337.Block118299
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 118298 :=
  Upper.cover_iff.trans trim

theorem combined_bound (h : Interval 74 118298) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Upper.combined_bound (trim.mpr h)

end MO239499.At337.Block118299
end
-- Block118099At337.lean
noncomputable section
namespace MO239499.At337.Block118099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 118098 :=
  Block118299.cover_iff.trans trim

theorem combined_bound (h : Interval 74 118098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block118299.combined_bound (trim.mpr h)

end MO239499.At337.Block118099
end
-- Block117099At337.lean
noncomputable section
namespace MO239499.At337.Block117099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 117098 :=
  Block118099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 117098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block118099.combined_bound (trim.mpr h)

end MO239499.At337.Block117099
end
-- Block116099At337.lean
noncomputable section
namespace MO239499.At337.Block116099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 116098 :=
  Block117099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 116098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block117099.combined_bound (trim.mpr h)

end MO239499.At337.Block116099
end
-- Block115099At337.lean
noncomputable section
namespace MO239499.At337.Block115099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 115098 :=
  Block116099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 115098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block116099.combined_bound (trim.mpr h)

end MO239499.At337.Block115099
end
-- Block114099At337.lean
noncomputable section
namespace MO239499.At337.Block114099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 114098 :=
  Block115099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 114098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block115099.combined_bound (trim.mpr h)

end MO239499.At337.Block114099
end
-- Block113099At337.lean
noncomputable section
namespace MO239499.At337.Block113099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 113098 :=
  Block114099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 113098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block114099.combined_bound (trim.mpr h)

end MO239499.At337.Block113099
end
-- Block112099At337.lean
noncomputable section
namespace MO239499.At337.Block112099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 112098 :=
  Block113099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 112098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block113099.combined_bound (trim.mpr h)

end MO239499.At337.Block112099
end
-- Block111099At337.lean
noncomputable section
namespace MO239499.At337.Block111099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 111098 :=
  Block112099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 111098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block112099.combined_bound (trim.mpr h)

end MO239499.At337.Block111099
end
-- Block110099At337.lean
noncomputable section
namespace MO239499.At337.Block110099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 110098 :=
  Block111099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 110098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block111099.combined_bound (trim.mpr h)

end MO239499.At337.Block110099
end
-- Block109099At337.lean
noncomputable section
namespace MO239499.At337.Block109099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 109098 :=
  Block110099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 109098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block110099.combined_bound (trim.mpr h)

end MO239499.At337.Block109099
end
-- Block108099At337.lean
noncomputable section
namespace MO239499.At337.Block108099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 108098 :=
  Block109099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 108098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block109099.combined_bound (trim.mpr h)

end MO239499.At337.Block108099
end
-- Block107099At337.lean
noncomputable section
namespace MO239499.At337.Block107099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 107098 :=
  Block108099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 107098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block108099.combined_bound (trim.mpr h)

end MO239499.At337.Block107099
end
-- Block106099At337.lean
noncomputable section
namespace MO239499.At337.Block106099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 106098 :=
  Block107099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 106098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block107099.combined_bound (trim.mpr h)

end MO239499.At337.Block106099
end
-- Block105099At337.lean
noncomputable section
namespace MO239499.At337.Block105099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 105098 :=
  Block106099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 105098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block106099.combined_bound (trim.mpr h)

end MO239499.At337.Block105099
end
-- Block104099At337.lean
noncomputable section
namespace MO239499.At337.Block104099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 104098 :=
  Block105099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 104098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block105099.combined_bound (trim.mpr h)

end MO239499.At337.Block104099
end
-- Block103099At337.lean
noncomputable section
namespace MO239499.At337.Block103099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 103098 :=
  Block104099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 103098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block104099.combined_bound (trim.mpr h)

end MO239499.At337.Block103099
end
-- Block102099At337.lean
noncomputable section
namespace MO239499.At337.Block102099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 102098 :=
  Block103099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 102098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block103099.combined_bound (trim.mpr h)

end MO239499.At337.Block102099
end
-- Block101099At337.lean
noncomputable section
namespace MO239499.At337.Block101099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 101098 :=
  Block102099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 101098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block102099.combined_bound (trim.mpr h)

end MO239499.At337.Block101099
end
-- Block100099At337.lean
noncomputable section
namespace MO239499.At337.Block100099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 100098 :=
  Block101099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 100098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block101099.combined_bound (trim.mpr h)

end MO239499.At337.Block100099
end
-- Block99099At337.lean
noncomputable section
namespace MO239499.At337.Block99099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 99098 :=
  Block100099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 99098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block100099.combined_bound (trim.mpr h)

end MO239499.At337.Block99099
end
-- Block98099At337.lean
noncomputable section
namespace MO239499.At337.Block98099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 98098 :=
  Block99099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 98098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block99099.combined_bound (trim.mpr h)

end MO239499.At337.Block98099
end
-- Block97099At337.lean
noncomputable section
namespace MO239499.At337.Block97099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 97098 :=
  Block98099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 97098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block98099.combined_bound (trim.mpr h)

end MO239499.At337.Block97099
end
-- Block96099At337.lean
noncomputable section
namespace MO239499.At337.Block96099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 96098 :=
  Block97099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 96098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block97099.combined_bound (trim.mpr h)

end MO239499.At337.Block96099
end
-- Block95099At337.lean
noncomputable section
namespace MO239499.At337.Block95099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 95098 :=
  Block96099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 95098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block96099.combined_bound (trim.mpr h)

end MO239499.At337.Block95099
end
-- Block94099At337.lean
noncomputable section
namespace MO239499.At337.Block94099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 94098 :=
  Block95099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 94098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block95099.combined_bound (trim.mpr h)

end MO239499.At337.Block94099
end
-- Block93099At337.lean
noncomputable section
namespace MO239499.At337.Block93099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 93098 :=
  Block94099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 93098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block94099.combined_bound (trim.mpr h)

end MO239499.At337.Block93099
end
-- Block92099At337.lean
noncomputable section
namespace MO239499.At337.Block92099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 92098 :=
  Block93099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 92098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block93099.combined_bound (trim.mpr h)

end MO239499.At337.Block92099
end
-- Block91099At337.lean
noncomputable section
namespace MO239499.At337.Block91099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 91098 :=
  Block92099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 91098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block92099.combined_bound (trim.mpr h)

end MO239499.At337.Block91099
end
-- Block90099At337.lean
noncomputable section
namespace MO239499.At337.Block90099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 90098 :=
  Block91099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 90098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block91099.combined_bound (trim.mpr h)

end MO239499.At337.Block90099
end
-- Block89099At337.lean
noncomputable section
namespace MO239499.At337.Block89099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 89098 :=
  Block90099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 89098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block90099.combined_bound (trim.mpr h)

end MO239499.At337.Block89099
end
-- Block88099At337.lean
noncomputable section
namespace MO239499.At337.Block88099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 88098 :=
  Block89099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 88098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block89099.combined_bound (trim.mpr h)

end MO239499.At337.Block88099
end
-- Block87099At337.lean
noncomputable section
namespace MO239499.At337.Block87099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 87098 :=
  Block88099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 87098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block88099.combined_bound (trim.mpr h)

end MO239499.At337.Block87099
end
-- Block86099At337.lean
noncomputable section
namespace MO239499.At337.Block86099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 86098 :=
  Block87099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 86098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block87099.combined_bound (trim.mpr h)

end MO239499.At337.Block86099
end
-- Block85099At337.lean
noncomputable section
namespace MO239499.At337.Block85099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 85098 :=
  Block86099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 85098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block86099.combined_bound (trim.mpr h)

end MO239499.At337.Block85099
end
-- Block84099At337.lean
noncomputable section
namespace MO239499.At337.Block84099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 84098 :=
  Block85099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 84098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block85099.combined_bound (trim.mpr h)

end MO239499.At337.Block84099
end
-- Block83099At337.lean
noncomputable section
namespace MO239499.At337.Block83099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 83098 :=
  Block84099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 83098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block84099.combined_bound (trim.mpr h)

end MO239499.At337.Block83099
end
-- Block82099At337.lean
noncomputable section
namespace MO239499.At337.Block82099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 82098 :=
  Block83099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 82098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block83099.combined_bound (trim.mpr h)

end MO239499.At337.Block82099
end
-- Block81099At337.lean
noncomputable section
namespace MO239499.At337.Block81099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 81098 :=
  Block82099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 81098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block82099.combined_bound (trim.mpr h)

end MO239499.At337.Block81099
end
-- Block80099At337.lean
noncomputable section
namespace MO239499.At337.Block80099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 80098 :=
  Block81099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 80098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block81099.combined_bound (trim.mpr h)

end MO239499.At337.Block80099
end
-- Block79099At337.lean
noncomputable section
namespace MO239499.At337.Block79099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 79098 :=
  Block80099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 79098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block80099.combined_bound (trim.mpr h)

end MO239499.At337.Block79099
end
-- Block78099At337.lean
noncomputable section
namespace MO239499.At337.Block78099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 78098 :=
  Block79099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 78098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block79099.combined_bound (trim.mpr h)

end MO239499.At337.Block78099
end
-- Block77099At337.lean
noncomputable section
namespace MO239499.At337.Block77099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 77098 :=
  Block78099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 77098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block78099.combined_bound (trim.mpr h)

end MO239499.At337.Block77099
end
-- Block76099At337.lean
noncomputable section
namespace MO239499.At337.Block76099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 76098 :=
  Block77099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 76098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block77099.combined_bound (trim.mpr h)

end MO239499.At337.Block76099
end
-- Block75099At337.lean
noncomputable section
namespace MO239499.At337.Block75099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 75098 :=
  Block76099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 75098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block76099.combined_bound (trim.mpr h)

end MO239499.At337.Block75099
end
-- Block74099At337.lean
noncomputable section
namespace MO239499.At337.Block74099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 74098 :=
  Block75099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 74098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block75099.combined_bound (trim.mpr h)

end MO239499.At337.Block74099
end
-- Block73099At337.lean
noncomputable section
namespace MO239499.At337.Block73099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 73098 :=
  Block74099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 73098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block74099.combined_bound (trim.mpr h)

end MO239499.At337.Block73099
end
-- Block72099At337.lean
noncomputable section
namespace MO239499.At337.Block72099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 72098 :=
  Block73099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 72098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block73099.combined_bound (trim.mpr h)

end MO239499.At337.Block72099
end
-- Block71099At337.lean
noncomputable section
namespace MO239499.At337.Block71099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 71098 :=
  Block72099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 71098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block72099.combined_bound (trim.mpr h)

end MO239499.At337.Block71099
end
-- Block70099At337.lean
noncomputable section
namespace MO239499.At337.Block70099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 70098 :=
  Block71099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 70098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block71099.combined_bound (trim.mpr h)

end MO239499.At337.Block70099
end
-- Block69099At337.lean
noncomputable section
namespace MO239499.At337.Block69099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 69098 :=
  Block70099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 69098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block70099.combined_bound (trim.mpr h)

end MO239499.At337.Block69099
end
-- Block68099At337.lean
noncomputable section
namespace MO239499.At337.Block68099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 68098 :=
  Block69099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 68098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block69099.combined_bound (trim.mpr h)

end MO239499.At337.Block68099
end
-- Block67099At337.lean
noncomputable section
namespace MO239499.At337.Block67099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 67098 :=
  Block68099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 67098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block68099.combined_bound (trim.mpr h)

end MO239499.At337.Block67099
end
-- Block66099At337.lean
noncomputable section
namespace MO239499.At337.Block66099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 66098 :=
  Block67099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 66098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block67099.combined_bound (trim.mpr h)

end MO239499.At337.Block66099
end
-- Block65099At337.lean
noncomputable section
namespace MO239499.At337.Block65099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 65098 :=
  Block66099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 65098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block66099.combined_bound (trim.mpr h)

end MO239499.At337.Block65099
end
-- Block64099At337.lean
noncomputable section
namespace MO239499.At337.Block64099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 64098 :=
  Block65099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 64098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block65099.combined_bound (trim.mpr h)

end MO239499.At337.Block64099
end
-- Block63099At337.lean
noncomputable section
namespace MO239499.At337.Block63099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 63098 :=
  Block64099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 63098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block64099.combined_bound (trim.mpr h)

end MO239499.At337.Block63099
end
-- Block62099At337.lean
noncomputable section
namespace MO239499.At337.Block62099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 62098 :=
  Block63099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 62098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block63099.combined_bound (trim.mpr h)

end MO239499.At337.Block62099
end
-- Block61099At337.lean
noncomputable section
namespace MO239499.At337.Block61099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 61098 :=
  Block62099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 61098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block62099.combined_bound (trim.mpr h)

end MO239499.At337.Block61099
end
-- Block60099At337.lean
noncomputable section
namespace MO239499.At337.Block60099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 60098 :=
  Block61099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 60098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block61099.combined_bound (trim.mpr h)

end MO239499.At337.Block60099
end
-- Block59099At337.lean
noncomputable section
namespace MO239499.At337.Block59099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 59098 :=
  Block60099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 59098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block60099.combined_bound (trim.mpr h)

end MO239499.At337.Block59099
end
-- Block58099At337.lean
noncomputable section
namespace MO239499.At337.Block58099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 58098 :=
  Block59099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 58098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block59099.combined_bound (trim.mpr h)

end MO239499.At337.Block58099
end
-- Block57099At337.lean
noncomputable section
namespace MO239499.At337.Block57099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 57098 :=
  Block58099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 57098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block58099.combined_bound (trim.mpr h)

end MO239499.At337.Block57099
end
-- Block56099At337.lean
noncomputable section
namespace MO239499.At337.Block56099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 56098 :=
  Block57099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 56098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block57099.combined_bound (trim.mpr h)

end MO239499.At337.Block56099
end
-- Block55099At337.lean
noncomputable section
namespace MO239499.At337.Block55099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 55098 :=
  Block56099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 55098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block56099.combined_bound (trim.mpr h)

end MO239499.At337.Block55099
end
-- Block54099At337.lean
noncomputable section
namespace MO239499.At337.Block54099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 54098 :=
  Block55099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 54098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block55099.combined_bound (trim.mpr h)

end MO239499.At337.Block54099
end
-- Block53099At337.lean
noncomputable section
namespace MO239499.At337.Block53099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 53098 :=
  Block54099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 53098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block54099.combined_bound (trim.mpr h)

end MO239499.At337.Block53099
end
-- Block52099At337.lean
noncomputable section
namespace MO239499.At337.Block52099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 52098 :=
  Block53099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 52098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block53099.combined_bound (trim.mpr h)

end MO239499.At337.Block52099
end
-- Block51099At337.lean
noncomputable section
namespace MO239499.At337.Block51099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 51098 :=
  Block52099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 51098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block52099.combined_bound (trim.mpr h)

end MO239499.At337.Block51099
end
-- Block50099At337.lean
noncomputable section
namespace MO239499.At337.Block50099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 50098 :=
  Block51099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 50098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block51099.combined_bound (trim.mpr h)

end MO239499.At337.Block50099
end
-- Block49099At337.lean
noncomputable section
namespace MO239499.At337.Block49099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 49098 :=
  Block50099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 49098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block50099.combined_bound (trim.mpr h)

end MO239499.At337.Block49099
end
-- Block48099At337.lean
noncomputable section
namespace MO239499.At337.Block48099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 48098 :=
  Block49099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 48098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block49099.combined_bound (trim.mpr h)

end MO239499.At337.Block48099
end
-- Block47099At337.lean
noncomputable section
namespace MO239499.At337.Block47099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 47098 :=
  Block48099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 47098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block48099.combined_bound (trim.mpr h)

end MO239499.At337.Block47099
end
-- Block46099At337.lean
noncomputable section
namespace MO239499.At337.Block46099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 46098 :=
  Block47099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 46098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block47099.combined_bound (trim.mpr h)

end MO239499.At337.Block46099
end
-- Block45099At337.lean
noncomputable section
namespace MO239499.At337.Block45099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 45098 :=
  Block46099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 45098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block46099.combined_bound (trim.mpr h)

end MO239499.At337.Block45099
end
-- Block44099At337.lean
noncomputable section
namespace MO239499.At337.Block44099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 44098 :=
  Block45099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 44098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block45099.combined_bound (trim.mpr h)

end MO239499.At337.Block44099
end
-- Block43099At337.lean
noncomputable section
namespace MO239499.At337.Block43099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 43098 :=
  Block44099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 43098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block44099.combined_bound (trim.mpr h)

end MO239499.At337.Block43099
end
-- Block42099At337.lean
noncomputable section
namespace MO239499.At337.Block42099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 42098 :=
  Block43099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 42098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block43099.combined_bound (trim.mpr h)

end MO239499.At337.Block42099
end
-- Block41099At337.lean
noncomputable section
namespace MO239499.At337.Block41099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 41098 :=
  Block42099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 41098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block42099.combined_bound (trim.mpr h)

end MO239499.At337.Block41099
end
-- Block40099At337.lean
noncomputable section
namespace MO239499.At337.Block40099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 40098 :=
  Block41099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 40098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block41099.combined_bound (trim.mpr h)

end MO239499.At337.Block40099
end
-- Block39099At337.lean
noncomputable section
namespace MO239499.At337.Block39099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 39098 :=
  Block40099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 39098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block40099.combined_bound (trim.mpr h)

end MO239499.At337.Block39099
end
-- Block38099At337.lean
noncomputable section
namespace MO239499.At337.Block38099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 38098 :=
  Block39099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 38098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block39099.combined_bound (trim.mpr h)

end MO239499.At337.Block38099
end
-- Block37099At337.lean
noncomputable section
namespace MO239499.At337.Block37099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 37098 :=
  Block38099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 37098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block38099.combined_bound (trim.mpr h)

end MO239499.At337.Block37099
end
-- Block36099At337.lean
noncomputable section
namespace MO239499.At337.Block36099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 36098 :=
  Block37099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 36098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block37099.combined_bound (trim.mpr h)

end MO239499.At337.Block36099
end
-- Block35099At337.lean
noncomputable section
namespace MO239499.At337.Block35099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 35098 :=
  Block36099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 35098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block36099.combined_bound (trim.mpr h)

end MO239499.At337.Block35099
end
-- Block34099At337.lean
noncomputable section
namespace MO239499.At337.Block34099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 34098 :=
  Block35099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 34098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block35099.combined_bound (trim.mpr h)

end MO239499.At337.Block34099
end
-- Block33099At337.lean
noncomputable section
namespace MO239499.At337.Block33099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 33098 :=
  Block34099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 33098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block34099.combined_bound (trim.mpr h)

end MO239499.At337.Block33099
end
-- Block32099At337.lean
noncomputable section
namespace MO239499.At337.Block32099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 32098 :=
  Block33099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 32098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block33099.combined_bound (trim.mpr h)

end MO239499.At337.Block32099
end
-- Block31099At337.lean
noncomputable section
namespace MO239499.At337.Block31099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 31098 :=
  Block32099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 31098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block32099.combined_bound (trim.mpr h)

end MO239499.At337.Block31099
end
-- Block30099At337.lean
noncomputable section
namespace MO239499.At337.Block30099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 30098 :=
  Block31099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 30098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block31099.combined_bound (trim.mpr h)

end MO239499.At337.Block30099
end
-- Block29099At337.lean
noncomputable section
namespace MO239499.At337.Block29099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 29098 :=
  Block30099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 29098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block30099.combined_bound (trim.mpr h)

end MO239499.At337.Block29099
end
-- Block28099At337.lean
noncomputable section
namespace MO239499.At337.Block28099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 28098 :=
  Block29099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 28098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block29099.combined_bound (trim.mpr h)

end MO239499.At337.Block28099
end
-- Block27099At337.lean
noncomputable section
namespace MO239499.At337.Block27099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 27098 :=
  Block28099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 27098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block28099.combined_bound (trim.mpr h)

end MO239499.At337.Block27099
end
-- Block26099At337.lean
noncomputable section
namespace MO239499.At337.Block26099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 26098 :=
  Block27099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 26098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block27099.combined_bound (trim.mpr h)

end MO239499.At337.Block26099
end
-- Block25099At337.lean
noncomputable section
namespace MO239499.At337.Block25099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 25098 :=
  Block26099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 25098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block26099.combined_bound (trim.mpr h)

end MO239499.At337.Block25099
end
-- Block24099At337.lean
noncomputable section
namespace MO239499.At337.Block24099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 24098 :=
  Block25099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 24098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block25099.combined_bound (trim.mpr h)

end MO239499.At337.Block24099
end
-- Block23099At337.lean
noncomputable section
namespace MO239499.At337.Block23099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 23098 :=
  Block24099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 23098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block24099.combined_bound (trim.mpr h)

end MO239499.At337.Block23099
end
-- Block22099At337.lean
noncomputable section
namespace MO239499.At337.Block22099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 22098 :=
  Block23099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 22098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block23099.combined_bound (trim.mpr h)

end MO239499.At337.Block22099
end
-- Block21099At337.lean
noncomputable section
namespace MO239499.At337.Block21099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 21098 :=
  Block22099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 21098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block22099.combined_bound (trim.mpr h)

end MO239499.At337.Block21099
end
-- Block20099At337.lean
noncomputable section
namespace MO239499.At337.Block20099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 20098 :=
  Block21099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 20098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block21099.combined_bound (trim.mpr h)

end MO239499.At337.Block20099
end
-- Block19099At337.lean
noncomputable section
namespace MO239499.At337.Block19099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 19098 :=
  Block20099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 19098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block20099.combined_bound (trim.mpr h)

end MO239499.At337.Block19099
end
-- Block18099At337.lean
noncomputable section
namespace MO239499.At337.Block18099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 18098 :=
  Block19099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 18098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block19099.combined_bound (trim.mpr h)

end MO239499.At337.Block18099
end
-- Block17099At337.lean
noncomputable section
namespace MO239499.At337.Block17099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 17098 :=
  Block18099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 17098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block18099.combined_bound (trim.mpr h)

end MO239499.At337.Block17099
end
-- Block16099At337.lean
noncomputable section
namespace MO239499.At337.Block16099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 16098 :=
  Block17099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 16098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block17099.combined_bound (trim.mpr h)

end MO239499.At337.Block16099
end
-- Block15099At337.lean
noncomputable section
namespace MO239499.At337.Block15099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 15098 :=
  Block16099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 15098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block16099.combined_bound (trim.mpr h)

end MO239499.At337.Block15099
end
-- Block14099At337.lean
noncomputable section
namespace MO239499.At337.Block14099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 14098 :=
  Block15099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 14098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block15099.combined_bound (trim.mpr h)

end MO239499.At337.Block14099
end
-- Block13099At337.lean
noncomputable section
namespace MO239499.At337.Block13099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 13098 :=
  Block14099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 13098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block14099.combined_bound (trim.mpr h)

end MO239499.At337.Block13099
end
-- Block12099At337.lean
noncomputable section
namespace MO239499.At337.Block12099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 12098 :=
  Block13099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 12098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block13099.combined_bound (trim.mpr h)

end MO239499.At337.Block12099
end
-- Block11099At337.lean
noncomputable section
namespace MO239499.At337.Block11099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 11098 :=
  Block12099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 11098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block12099.combined_bound (trim.mpr h)

end MO239499.At337.Block11099
end
-- Block10099At337.lean
noncomputable section
namespace MO239499.At337.Block10099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 10098 :=
  Block11099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 10098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block11099.combined_bound (trim.mpr h)

end MO239499.At337.Block10099
end
-- Block9099At337.lean
noncomputable section
namespace MO239499.At337.Block9099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 9098 :=
  Block10099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 9098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block10099.combined_bound (trim.mpr h)

end MO239499.At337.Block9099
end
-- Block8099At337.lean
noncomputable section
namespace MO239499.At337.Block8099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 8098 :=
  Block9099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 8098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block9099.combined_bound (trim.mpr h)

end MO239499.At337.Block8099
end
-- Block7099At337.lean
noncomputable section
namespace MO239499.At337.Block7099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 7098 :=
  Block8099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 7098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block8099.combined_bound (trim.mpr h)

end MO239499.At337.Block7099
end
-- Block6099At337.lean
noncomputable section
namespace MO239499.At337.Block6099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 6098 :=
  Block7099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 6098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block7099.combined_bound (trim.mpr h)

end MO239499.At337.Block6099
end
-- Block5099At337.lean
noncomputable section
namespace MO239499.At337.Block5099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 5098 :=
  Block6099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 5098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block6099.combined_bound (trim.mpr h)

end MO239499.At337.Block5099
end
-- Block4099At337.lean
noncomputable section
namespace MO239499.At337.Block4099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 4098 :=
  Block5099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 4098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block5099.combined_bound (trim.mpr h)

end MO239499.At337.Block4099
end
-- Block3099At337.lean
noncomputable section
namespace MO239499.At337.Block3099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 3098 :=
  Block4099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 3098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block4099.combined_bound (trim.mpr h)

end MO239499.At337.Block3099
end
-- Block2099At337.lean
noncomputable section
namespace MO239499.At337.Block2099
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 2098 :=
  Block3099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 2098) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block3099.combined_bound (trim.mpr h)

end MO239499.At337.Block2099
end
-- Block1424At337.lean
noncomputable section
namespace MO239499.At337.Block1424
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 1423 :=
  Block2099.cover_iff.trans trim

theorem combined_bound (h : Interval 74 1423) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block2099.combined_bound (trim.mpr h)

end MO239499.At337.Block1424
end
-- Block749At337.lean
noncomputable section
namespace MO239499.At337.Block749
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 748 :=
  Block1424.cover_iff.trans trim

theorem combined_bound (h : Interval 74 748) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block1424.combined_bound (trim.mpr h)

end MO239499.At337.Block749
end
-- Block74At337.lean
noncomputable section
namespace MO239499.At337.Block74
open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

theorem cover_iff : Covers dClass ↔ Interval 74 73 :=
  Block749.cover_iff.trans trim

theorem combined_bound (h : Interval 74 73) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Block749.combined_bound (trim.mpr h)

end MO239499.At337.Block74
end

-- ClassCover337.lean
section

/-!
# MO 239499 · Class cover and product bound at (1,337)

Alienchisel · 1 January 2027 UTC. Uses ordinarybob's R3 refined by 1-13rm0d.
The linked certificates have reduced the inclusive prime interval to 74 through 73.
No assumption on the class number or the square class of dClass is needed.
-/

noncomputable section
namespace MO239499.At337.ClassCover

open scoped NumberField
open MO239499.At337
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.RootInterval (Interval)
open MO239499.At337.KernelBound (Attained Covers SqKernel)

/-- After checking the block starting at 74, the two bounds on p are inconsistent. -/
theorem empty_interval : Interval 74 73 := by
  intro p _ hl hu
  omega

/-- Every ideal class is square or becomes square after multiplication by dClass. -/
theorem class_cover : Covers dClass :=
  Block74.cover_iff.mpr empty_interval

/-- The parity patterns and the squaring kernel together allow at most four choices. -/
theorem product_bound :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  KernelBound.combined class_cover

/-- The same bound in the form used to count ideal labels. -/
theorem label_bound :
    Nat.card (Attained × SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 := by
  rw [Nat.card_prod]
  exact product_bound

end MO239499.At337.ClassCover

end
end

-- Sixteen337.lean
section

/-!
# MO 239499 · At most sixteen field square classes at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
The prime-interval proof supplies the unconditional bound on the number
of pattern and root-ideal label pairs. Every such pair contributes at most
four classes. This counts field square classes, not rational points.
-/

noncomputable section
namespace MO239499.At337.Sixteen
open MO239499.At337.Norm (Classes)

/-- The product bound counts pattern and label together. -/
theorem index_le_four : Nat.card Index ≤ 4 :=
  ClassCover.label_bound

theorem count_subset {D : Set Classes} (hD : D ⊆ admissible) :
    Finite ↥D ∧ Nat.card ↥D ≤ 16 := by
  obtain ⟨hf, hn⟩ := index_bound hD
  exact ⟨hf, hn.trans (Nat.mul_le_mul_right 4 index_le_four)⟩

/-- Count the entire family defined by integral representatives and attained patterns. -/
theorem at_most_sixteen :
    Finite ↥admissible ∧ Nat.card ↥admissible ≤ 16 :=
  count_subset (Set.Subset.refl _)

/-- No assumptions about the class group or the trial products remain. -/
theorem points_at_most_sixteen :
    Finite ↥affineClasses ∧ Nat.card ↥affineClasses ≤ 16 :=
  count_subset affine_subset

end MO239499.At337.Sixteen

end
end

-- AffineCover337.lean
section

/-!
# MO 239499 · The trial products cover every affine point at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt the finite set argument in FourClasses49. At 337 the upper bound
is unconditional. Equality concerns the admissible family. Only one
inclusion is needed from the rational affine image.
-/

noncomputable section
namespace MO239499.At337.AffineCover
open scoped NumberField
open MO239499.At337.Cubic (K t m)
open MO239499.At337.Local (f theta value weight Covered)
open MO239499.At337.Norm (pointClass class_eq_iff_field)
open MO239499.At337.Distinct (Bits candidate card_candidates)
open MO239499.At337.Sixteen (admissible affineClasses at_most_sixteen)

/-- The range of the four-flag map uses the original integral representatives. -/
theorem candidates_subset : Set.range candidate ⊆ admissible := by
  rintro _ ⟨⟨i, j, k, l⟩, rfl⟩
  exact Trial.candidate_mem i j k l

/-- Sixteen distinct members exhaust the finite family of size at most sixteen. -/
theorem exhaust : Set.range candidate = admissible := by
  obtain ⟨hf, hn⟩ := at_most_sixteen
  have h : Nat.card ↥admissible ≤ Nat.card ↥(Set.range candidate) :=
    hn.trans_eq card_candidates.symm
  exact Set.eq_of_subset_of_ncard_le candidates_subset h hf

/-- We make no assumption that every trial class is realized by an affine point. -/
theorem affine_subset_candidates : affineClasses ⊆ Set.range candidate := by
  rw [exhaust]
  exact Sixteen.affine_subset

/-- Convert a class equality to the product in the order required by Local.Covered. -/
theorem candidate_eq_point_iff (s : Bits) (x : ℚ) :
    candidate s = pointClass x ↔
      IsSquare (((value t m (weight s.1 s.2.1 s.2.2.1 s.2.2.2) : 𝓞 K) : K) *
        ((x : K) - ((theta t m : 𝓞 K) : K))) := by
  unfold candidate Trial.candidate pointClass
  exact class_eq_iff_field _ _

/-- The equation of the curve is the only hypothesis, including for nonintegral x. -/
theorem covered {x y : ℚ} (h : y ^ 2 = f x) : Covered t m x := by
  have hm : pointClass x ∈ affineClasses := ⟨x, ⟨y, h⟩, rfl⟩
  obtain ⟨⟨i, j, k, l⟩, he⟩ := affine_subset_candidates hm
  exact ⟨i, j, k, l, (candidate_eq_point_iff (i, j, k, l) x).mp he⟩

end MO239499.At337.AffineCover

end
end

-- TwoAffine337.lean
section

/-!
# MO 239499 · Two possible affine square classes at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Following the affine count at (1,49), apply the tests to each rational
point before counting. Here three switches vanish. The last weight
represents the class of the known point, with a square denominator.
-/

noncomputable section
namespace MO239499.At337.TwoAffine
open scoped NumberField
open MO239499.At337.Local (f value known known_point)
open MO239499.At337.Cubic (K theta337 t m)
open MO239499.At337.Norm (Classes pointClass classOf class_eq_iff_field)
open MO239499.At337.Sixteen (affineClasses)

/-- Apply the tests at 3, modulo 4 and at the real place to the global cover. -/
theorem square_alternatives {x y : ℚ} (h : y ^ 2 = f x) :
    IsSquare ((x : K) - (theta337 : K)) ∨
    IsSquare (((value t m MO239499.At337.Local.known : 𝓞 K) : K) * ((x : K) - (theta337 : K))) :=
  Cubic.two_of_covered h (AffineCover.covered h)

/-- The first alternative means that the point shift has trivial square class. -/
theorem one_iff (x : ℚ) :
    pointClass x = 1 ↔ IsSquare ((x : K) - (theta337 : K)) := by
  unfold pointClass
  rw [show (1 : Classes) = classOf 1 from rfl, class_eq_iff_field, Units.val_one, mul_one]
  rfl

/-- The last trial weight is the integral numerator of the known point.
Its square denominator can be removed from the test. -/
theorem known_iff (x : ℚ) :
    pointClass x = pointClass (9365220901 / 1674^2) ↔
      IsSquare (((value t m MO239499.At337.Local.known : 𝓞 K) : K) * ((x : K) - (theta337 : K))) := by
  rw [Trial.known_eq, mul_comm, Integral.test_iff known_point]
  unfold pointClass
  exact class_eq_iff_field _ _

/-- No integrality or class-group hypothesis is required. -/
theorem point_cases {x y : ℚ} (h : y ^ 2 = f x) :
    pointClass x = 1 ∨ pointClass x = pointClass (9365220901 / 1674^2) :=
  (square_alternatives h).imp (one_iff x).mpr (known_iff x).mpr

theorem affine_subset_two :
    affineClasses ⊆ ({1, pointClass (9365220901 / 1674^2)} : Set Classes) := by
  rintro _ ⟨x, ⟨y, h⟩, rfl⟩
  exact point_cases h

/-- Count square classes, allowing different points to have the same class. -/
theorem at_most_two :
    Finite ↥affineClasses ∧ Nat.card ↥affineClasses ≤ 2 := by
  refine ⟨Sixteen.points_at_most_sixteen.1, ?_⟩
  have hn : ({1, pointClass (9365220901 / 1674^2)} : Set Classes).ncard ≤ 2 := by
    simpa only [Set.ncard_singleton] using
      (Set.ncard_insert_le (1 : Classes) {pointClass (9365220901 / 1674^2)})
  exact (Set.ncard_le_ncard affine_subset_two).trans hn

end MO239499.At337.TwoAffine

end
end

-- Quotient337.lean
section

/-!
# MO 239499 · Exactly two rational point classes modulo doubling at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob’s R3 refined by 1-13rm0d.
Use the two named square classes directly. Infinity has class zero, and the
affine alternatives give zero or the class of the original point P.
At337.known separates these two classes. No rank assumption is needed.
-/

noncomputable section
namespace MO239499.At337.Count
open MO239499.Nodal WeierstrassCurve WeierstrassCurve.Affine

local notation "W₀" => model 337

private theorem curve {x y : ℚ} (h : (W₀).Nonsingular x y) : y ^ 2 = Local.f x := by
  have he := (equation_iff _ _).mp ((nonsingular_iff _ _).mp h).1
  norm_num [model, E] at he
  unfold Local.f
  linarith

/-- Both cases use the same rational curve and field as the affine classification. -/
theorem affine_cases {x y : ℚ} (h : (W₀).Nonsingular x y) :
    cl (Point.some x y h) = 0 ∨ cl (Point.some x y h) = cl P := by
  rcases TwoAffine.point_cases (curve h) with h0 | hp
  · exact Or.inl ((class_zero _).mpr (Halve.halve_of_trivial h h0))
  · right
    have he : Norm.pointClass x = Norm.pointClass (9365220901 / 2802276) := by
      rw [show (2802276 : ℚ) = 1674^2 by norm_num]
      exact hp
    unfold P
    exact Chord.cl_eq h _ he

/-- Infinity is already in the zero class. -/
theorem point_cases (R : (W₀).Point) : cl R = 0 ∨ cl R = cl P := by
  cases R with
  | zero =>
    left
    change cl (0 : (W₀).Point) = 0
    exact map_zero cl
  | some x y h => exact affine_cases h

theorem class_cases (c : Classes (W₀)) : c = 0 ∨ c = cl P := by
  obtain ⟨R, hr⟩ := QuotientAddGroup.mk'_surjective (twice (W₀)).range c
  change cl R = c at hr
  rw [← hr]
  exact point_cases R

/-- Enumerate the two quotient classes by the origin and the known point. -/
def representative : Bool → Classes (W₀)
  | false => 0
  | true => cl P

theorem bijective : Function.Bijective representative := by
  constructor
  · intro i j he
    cases i <;> cases j
    · rfl
    · exact (MO239499.At337.known he.symm).elim
    · exact (MO239499.At337.known he).elim
    · rfl
  · intro c
    rcases class_cases c with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩

theorem card_eq_two : Nat.card (Classes (W₀)) = 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective representative bijective),
    Nat.card_eq_fintype_card]
  decide

/-- The exact hypothesis of the conditional exclusion at 337. -/
theorem descentBound : DescentBound 337 :=
  ⟨Finite.of_surjective representative bijective.2, card_eq_two.le⟩

end MO239499.At337.Count

end
end

-- FourBound337.lean
section

/-!
# MO 239499 · Four normalized candidate pairs below 463

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Keep the hypotheses of Retro.five_or_bound_unconditional. The descent
at 337 and the three primality assumptions now rule out product 337 in
either order. No condition on the quotient by triples at 331 is used.
-/

namespace MO239499.Retro.After337
open MO239499.CurvePairs

/-- The unit condition modulo 5 follows inside prime_branch. -/
theorem avoid337 {s u v n : ℕ} (hmin : 17 < s)
    (hu : u%6 = 1) (hv : v%6 = 1)
    (hp : (36*s+1).Prime) (hq : (4*s*u+1).Prime) (hr : (4*s*v+1).Prime)
    (he : 4+n^2 = N s u v) : u*v ≠ 337 := by
  intro eq
  unfold N at he
  have lower := At337.prime_branch At337.Count.descentBound hmin hu hv hp hq hr he
    (le_of_eq eq.symm)
  omega

def four : List (ℕ × ℕ) := large.filter (fun p => decide (p.1*p.2 ≠ 337))

theorem four_count : four = [(1,259),(1,331),(1,349),(1,379)] ∧
    four.length = 4 ∧ four.Nodup := by decide +kernel

/-- The same normalized hypotheses as for five candidates, with both orders allowed. -/
theorem four_or_bound_unconditional
    {s u v z n : ℕ} (hs : s.Prime) (hmin : 17 < s)
    (hu : u%6 = 1) (hv : v%6 = 1) (hne : u ≠ v)
    (hp : (36*s+1).Prime) (hq : (4*s*u+1).Prime) (hr : (4*s*v+1).Prime)
    (hz : z*u*v = (36*s+1)*(u+v)+9) (he : 4+n^2 = N s u v) :
    463 ≤ u*v ∨ (u,v) ∈ four ∨ (v,u) ∈ four := by
  have ne := avoid337 hmin hu hv hp hq hr he
  rcases five_or_bound_unconditional hs hmin hu hv hne hp hq hr hz he with lo | hm | hm
  · exact Or.inl lo
  · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hm, decide_eq_true ne⟩))
  · have nv : v*u ≠ 337 := by rwa [Nat.mul_comm]
    exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hm, decide_eq_true nv⟩))

end MO239499.Retro.After337

end

-- Exceptional337.lean
section

/-!
# MO 239499 · Four pairs for the original exceptional case

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Reuse the normalization in Retro.exceptional_five. The four-pair conclusion
holds for any matching Triple, in particular for the original witnesses.
-/

namespace MO239499.Retro.After337
open MO239499.Normalized MO239499.Exceptional

/-- Keep the given normalization and the order of its two ordinary factors. -/
theorem four_of_triple {s p q r n u v z : ℕ} (x : Case p q r n)
    (hm : multiplier p n = 3) (hs : s.Prime) (hne : q ≠ r)
    (t : Triple s p q r u v z) :
    463 ≤ u*v ∨ (u,v) ∈ four ∨ (v,u) ∈ four := by
  have lower := MO239499.Exceptional.Fixed.improved_min x hm
  rw [t.hp] at lower
  have hmin : 17 < s := by omega
  have huv : u ≠ v := by
    intro h
    exact hne (t.hq.trans (by rw [h, ← t.hr]))
  have he := x.eq
  have hz := t.eq
  have hp' := x.hp
  have hq' := x.hq
  have hr' := x.hr
  rw [t.hp,t.hq,t.hr] at he
  rw [t.hp] at hz hp'
  rw [t.hq] at hq'
  rw [t.hr] at hr'
  exact four_or_bound_unconditional hs hmin t.u6 t.v6 huv hp' hq' hr' hz he

/-- The hypotheses of Retro.exceptional_five_unconditional, with 337 excluded. -/
theorem exceptional_four_unconditional
    {s p q r n : ℕ} (x : Case p q r n) (hm : multiplier p n = 3)
    (hp : p = 36*s+1) (hs : s.Prime) (hne : q ≠ r) :
    ∃ u v z : ℕ, Triple s p q r u v z ∧
      (463 ≤ u*v ∨ (u,v) ∈ four ∨ (v,u) ∈ four) := by
  obtain ⟨u,v,z,t⟩ := normalize x hm hp hs
  exact ⟨u,v,z,t,four_of_triple x hm hs hne t⟩

end MO239499.Retro.After337

end
