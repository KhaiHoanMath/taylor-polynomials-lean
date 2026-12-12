import TaylorGalois.CentralOrder
import TaylorGalois.CentralSmall

/-! # The first exceptional central-binomial section -/

namespace TaylorGalois.Central
open Binomial

theorem quartic : image (central ℚ 4) = alt (central ℚ 4) :=
  central_four (divides (n := 4) (j := 3) (by decide) (by norm_num) (by decide) (by decide))

end TaylorGalois.Central
