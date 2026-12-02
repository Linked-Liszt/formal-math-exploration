"""Exact audit of arXiv:1812.01517v1, printed pp. 24–25. Standard library."""
from fractions import Fraction as F
from random import Random

# Terminals first: hub, mid-left, mid-right, top-left/right, bottom-left/right.
# Interior 7,8,9,10 = upper left/right, lower left/right.
COMMON = [(10,0),(9,0),(1,0),(7,0),(8,0),(2,0),(9,10),(1,9),
          (1,7),(7,8),(8,2),(2,10),(6,10),(5,9),(3,7),(4,8)]

def response(weights, upper):
    matrix = [[F(0) for _ in range(11)] for _ in range(11)]
    for (u,v), w in zip(COMMON + ([(3,4)] if upper else [(5,6)]), weights, strict=True):
        matrix[u][u] += w
        matrix[v][v] += w
        matrix[u][v] -= w
        matrix[v][u] -= w
    for v in reversed(range(7,11)):
        matrix = [[matrix[i][j] - matrix[i][v]*matrix[v][j]/matrix[v][v]
                   for j in range(v)] for i in range(v)]
    return matrix

def transform(weights, repaired=False):
    a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q = weights
    alpha = g*m*n + g*m*q + g*n*q + m*n*q
    beta = q*(a*b+a*g+a*h+a*n+b*g+b*l+b*m+g*h+g*l+h*l+h*m+l*n)
    gamma = g*h*l*q*(d*e+d*j+d*k+e*i+e*j+i*j+i*k+(j*k if repaired else i*j*k))
    delta = g*h*l*q*(d*p+i*p+e*o+k*o+j*o+j*p+o*p)
    s = alpha+beta
    x = alpha+(b+h)*m*q
    y = alpha+(a+l)*n*q
    u = gamma+(d+i)*g*h*l*p*q
    v = gamma+(e+k)*g*h*l*o*q
    t = i*j*k*s
    den = t+gamma+delta
    return (a*x/s,b*y/s,
            c+(h*j*k*q*(a*b+a*g+b*g+b*l+b*m)-g*h*l*q*(d*e+d*j+d*k+d*p+e*j))/(j*k*s),
            d+d*u/t,e+e*v/t,
            f+(i*j*l*q*(a*b+a*g+a*h+a*n+b*g)-g*h*l*q*(d*e+d*j+e*i+e*j+e*o))/(i*j*s),
            x*y/(m*n*s),h*y/s,i+u/(j*k*s),(t+u)*(t+v)/(i*k*s*den),
            k+k*v/t,l*x/s,x/(g*n),y/(g*m),o*(t+u)/den,p*(t+v)/den,h*g*j*l*o*p*q/den)

def run():
    rng = Random(181201517)
    datasets = [[1]*17, [1]*8+[2]+[1]*8] + [[rng.randint(1,3) for _ in range(17)] for _ in range(100)]
    for repaired in [False, True]:
        valid = matches = 0
        for index, row in enumerate(datasets):
            w = list(map(F,row))
            upper = transform(w,repaired)
            if min(upper) <= 0:
                continue
            lower, other = response(w,False), response(upper,True)
            valid += 1
            matches += lower == other
            if index < 2:
                print(repaired,index,min(upper),lower[3][4],other[3][4],lower == other)
            if index == 0:
                assert lower == other
            if index == 1 and not repaired:
                assert (min(upper), lower[3][4], other[3][4]) == (F(1,52),F(-1,19),F(-27461,528580))
            if repaired:
                assert lower == other, row
        assert (valid,matches) == (94,94 if repaired else 28)
        print('repaired, positive, equal:', repaired,valid,matches)
if __name__ == '__main__':
    run()
