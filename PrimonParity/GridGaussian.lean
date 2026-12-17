import PrimonParity.Grid

/-!
# Compact sign certificates for the gaussian gas

Each block checks eight adjacent closed cells. There are 192 cells and
two extra endpoint checks at higher Taylor order.
-/

namespace PrimonParity.Fixed.Gaussian

private theorem cells64 : On .positive .gaussian 64 72 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells72 : On .positive .gaussian 72 80 :=
  block_valid (by decide) (by decide +kernel)

theorem positive : On .positive .gaussian 64 80 :=
  On.glue cells64 cells72

private theorem cells80 : On .decreasing .gaussian 80 88 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells88 : On .decreasing .gaussian 88 96 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells96 : On .decreasing .gaussian 96 104 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells104 : On .decreasing .gaussian 104 112 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells112 : On .decreasing .gaussian 112 120 :=
  block_valid (by decide) (by decide +kernel)

theorem decreasing : On .decreasing .gaussian 80 120 :=
  On.glue cells80 (On.glue cells88 (On.glue cells96 (On.glue cells104
    cells112)))

private theorem cells120 : On .negative .gaussian 120 128 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells128 : On .negative .gaussian 128 136 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells136 : On .negative .gaussian 136 144 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells144 : On .negative .gaussian 144 152 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells152 : On .negative .gaussian 152 160 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells160 : On .negative .gaussian 160 168 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells168 : On .negative .gaussian 168 176 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells176 : On .negative .gaussian 176 184 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells184 : On .negative .gaussian 184 192 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells192 : On .negative .gaussian 192 200 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells200 : On .negative .gaussian 200 208 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells208 : On .negative .gaussian 208 216 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells216 : On .negative .gaussian 216 224 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells224 : On .negative .gaussian 224 232 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells232 : On .negative .gaussian 232 240 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells240 : On .negative .gaussian 240 248 :=
  block_valid (by decide) (by decide +kernel)

private theorem cells248 : On .negative .gaussian 248 256 :=
  block_valid (by decide) (by decide +kernel)

theorem negative : On .negative .gaussian 120 256 :=
  On.glue cells120 (On.glue cells128 (On.glue cells136 (On.glue cells144
    (On.glue cells152 (On.glue cells160 (On.glue cells168
    (On.glue cells176 (On.glue cells184 (On.glue cells192
    (On.glue cells200 (On.glue cells208 (On.glue cells216
    (On.glue cells224 (On.glue cells232 (On.glue cells240
    cells248)))))))))))))))

theorem endpoint1 : Claim.trueAt .positive .gaussian (decimal 14631362450331257187804335426931752811116307) :=
  point_valid (by decide) (by decide +kernel)

theorem endpoint2 : Claim.trueAt .negative .gaussian (decimal 14631362450331257187804335426931752811116308) :=
  point_valid (by decide) (by decide +kernel)

end PrimonParity.Fixed.Gaussian
