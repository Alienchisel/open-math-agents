"""Exact arithmetic checks for the (1,49) basis and the zero-class representative."""
from fractions import Fraction as F


def check(ok, fact):
    if not ok:
        raise ValueError(fact)


def multiply(x, y):
    # Multiply polynomials and reduce w^3 to 11464*w + 472434.
    z = [0]*5
    for i in range(3):
        for j in range(3):
            z[i+j] += x[i]*y[j]
    for d in (4, 3):
        z[d-2] += 11464*z[d]
        z[d-3] += 472434*z[d]
    return tuple(z[:3])


def combine(*terms):
    return tuple(sum(k*v[i] for k, v in terms) for i in range(3))


def coords(v):
    c = F(v[1] + 64*v[2], 882)
    b = v[2] - 441*c
    a = v[0] + 7809*b + 3387762*c
    return a, b, c


def curve(t):
    return t**3 + 499*t*t + 26019*t - 583443


def main():
    one = (1, 0, 0)
    theta = (-7809, -64, 1)
    theta2 = multiply(theta, theta)
    omega = combine((1, theta2), (499, theta))
    check(omega == (-3387762, -27342, 441), "Omega coefficients")
    det = theta[1]*omega[2] - theta[2]*omega[1]
    check(det == -882, "Change of basis")
    check(combine((1, multiply(theta2, theta)), (499, theta2), (26019, theta),
                  (-583443, one)) == (0, 0, 0), "Root of curve polynomial")
    for v in (one, (0, 1, 0), (0, 0, 1)):
        a, b, c = coords(v)
        check(combine((a, one), (b, theta), (c, omega)) == v, "Inverse matrix")
    check(coords(theta2) == (0, -499, 1), "Theta squared")
    check(coords(multiply(theta, omega)) == (583443, -26019, 0), "Theta times omega")
    check(coords(multiply(omega, omega)) == (583443*499, 583443, -26019), "Omega squared")
    print(f"Basis determinant {det}. Root, inverse and all basis products verified.")
    x, y = -399, -2226
    check(y*y == curve(x) and y != 0, "Affine base point")
    m = F(3*x*x + 998*x + 26019, 2*y)
    u = m*m - 499 - 2*x
    v = m*(x - u) - y
    check(v*v == curve(u) and (u, v) == (F(2414916, 53**2), F(4768712487, 53**3)),
          "Affine double")
    print(f"Twice ({x}, {y}) equals ({u}, {v}).")


if __name__ == "__main__":
    main()
