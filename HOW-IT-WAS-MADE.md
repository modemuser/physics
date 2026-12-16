# How this was made

The [README](https://github.com/modemuser/physics#how-this-was-made) says it in two paragraphs. This is the longer version, for anyone who wants to know how one person, not a
physicist, came to write papers on particles, spacetime, gravity and the quantum in five weeks, and why the result is
built the way it is.

## The spark

When I was a teenager I read New Scientist, and I have read it ever since. Add the documentaries, the lectures, books
like *The Elegant Universe*, and a plain curiosity about everything. One thing never stopped amazing me: when we look
up at the night sky, the biggest thing we see is the whole sky, and it is also the oldest, and in the Big Bang it is
the smallest. The largest, the oldest and the smallest are one thing. The papers now open with that picture, because
it is where this started for me.

## Why

Behind the amazement was a plain wish: I wanted to understand the universe I live in, how it works. The picture I started
from is simple: count in whole numbers, zeros and ones, one tick after another; add the counts up and take their
ratios; watch small rings of two, three and five click along. You do not need to be Einstein to follow that. Very
early on I saw physics in it, and then I saw gravity in it. That gave me the question: gravity and whole numbers, the
quantum, are known not to fit together, so what exactly is the holdup with quantizing gravity? I thought I would find
out what the holdup is. Not in a million years did I think I would end up with a framework that seems to fit what we
observe rather well.

My general knowledge is broad and goes deeper than it may sound, but on any single subject it is shallow next to a
specialist's: I am not a professor of anything, least of all quantum physics. I know what a Lorentzian form is the way
a reader of popular science knows it, geometrically, not from having done the exercises. I did mathematics at school
and at university, and I loved the ideas and struggled with the rote learning. Where I do have solid ground is my own
trade: the basics of discrete mathematics, Boolean algebra and knowledge engineering, and above all the language of
code, which I learned deeply. I can see a complicated shape far better in source code than in
mathematical notation, or in words for that matter: written as code, it becomes something I can read, run and take
apart. Code is the language I think in. What is hard, and what stopped me for years, is writing ideas down in the
notation of mathematics and physics, at the depth where they either hold or break.

## What the machines did, and what I did

So I worked with AI agents, Claude and Gemini. They put my thoughts into mathematics, checked whether the mathematics
holds together, found the logical flaws quickly, and tested whether the result tells the story of the measured universe.
Then round again. It is the loop a theoretical physicist works in, and I could not have run it on my own.

The machines know far more than I do, in breadth and in the depth of every single subject. So what did I bring? I came
to see it in frequencies. A machine has the long wavelengths: it has read nearly every book and paper, years and years
back, and remembers an astonishing amount of it. It also has the short ones: within its context window, a few dozen
pages of the work at hand, its attention is superhuman, and it keeps track of every idea there far better than I can.
What it lacks is the middle. Each agent saw only part of the work and forgot what had happened the day before.

The middle is what I brought: a context window of a day, a week, a month. "Hold on, yesterday we did this; have you
forgotten?" "Go back to last week, it is there, look for it like this." A few times I went back to the very beginning
and connected dots that were simply out of reach for the agents. The work ran in layers (Claude orchestrated subagents,
among them a Gemini orchestrator with subagents of its own, all on one machine), and I was the one context that held it
together and steered.

Three more things came from my side, and the first is the one I find hardest to put into words. It is not only that I
held more of the work in mind than any agent could. Something happened in that holding: a synthesis. The machines
brought pieces, many of them, from everything they had read. I chose among them. Some fitted at once. Some were clunky,
and I laid them beside the path as building blocks that might come in handy later, and some did.

What did the choosing is not a list. The knowledge in my mind is a loose net, weighted by how much each piece has been
trusted, and using it changes it. A connection that carries a step gets stronger; one that is never used loosens. The
paths that keep being walked become the path. None of its stones is screwed down: any one can still be lifted out, and
some were. But the more a path is used, the harder its stones are to move. That is how the path was built: not seen
once and then followed, but laid stone by stone and cemented by walking on it. The machines brought the stones; the
walking was mine.

The second is the zoom. The machines can work through every detail, and that is a strength, but again and again
someone has to step back and ask what we actually want, and there are several levels of stepping back. They had to be
told to zoom out. They also brought a habit, picked up from all they had read, and I pushed back on it regularly: reach
for a number, try a fit, look for the physics too eagerly, instead of thinking it through with the pieces we already
had.

The third, the steering wheel, was something else again: a geometric view. I see shapes, literally, in my mind, and
often I cannot say where they come from. Some are simple: triangles, squares, rings that click round. Some are less
simple. I kept seeing tetrahedra, and sometimes two of them, the same tetrahedron twice, one turned a little against
the other. Only later did I learn that this is a strong sign of a quaternion, and quaternions run through the whole
framework. I also see what I call the in-between values: not the points of a lattice but the places between them, a
turn that stops at an eighth instead of a quarter, where a 1/√2 appears. To me they are gradients, the smooth part
between the whole numbers, and they turned out to be exactly where the observer's side of the universe lives.

Other shapes are not geometric at all, and yet they are shapes. When we went looking for the strong force, I could not
have drawn it, but I could feel its outline: something that holds near and lets go far, while the charge pushes
outward, and the two find a balance. I see that the way I see a tetrahedron, as a form that a calculation either fits
or does not. I would tell the machines that I see a structure there, or that I have a hunch: the lens is missing
from the screen; we see the average of the layers; we all face the same wall, so the direction comes for free. These
were simple shapes, not calculations, and they turned out to be right far more often than I would expect by chance.

Maybe that is no accident. The structure underneath is geometry (E8, its projections, the golden ratio, old maps like
Mercator's), and there are only a few simple shapes it can take, so a mind that sees shapes is searching where the
answers are. And the machines, I came to think, work in shapes too, in their own way. Inside them every idea is a
direction in a space of very many dimensions, and two things that are alike but slightly turned are two directions at a
small angle. When I said "I see a shape here," they could look for where in E8 something has that shape, and the
calculation said whether it really does. That may be why we worked so well together: I brought the shape, they found
where it lives, and the computation decided. When the work is done I will go back through the logs and count how many
of my hunches held, the misses included.

People call this kind of pairing a centaur, a human head on a machine's body, and for a generalist it works remarkably
well.

## Why this route, and why me

The route itself began with those rings of two, three and five. I tried everything on them, whole networks of the
simplest switches, and out of nothing but those switches came a latch, and then memory. When I paired the numbers up
symmetrically, a ladder presented itself, and I started to climb. On the third or fourth rung I had a choice. I took
the usual step at first, and only later found the one that made the ladder uniform: at every rung, one more
reflection. Climbed that way, it leads to E8. I had heard of an E8 theory of everything, and that it had been shown
not to work. That made me more curious, not less. If an amateur could reach the same structure that quickly, what was
wrong with it? The structure, or the way it had been used?

So I kept climbing. What is E9, then? E10? I was free to ask because physics did not hold me down. Someone trained in
physics would rightly ask at once what one more step does to the universe: one more dimension, and what would that
mean? As an outsider, I didn't ask. Dimensions did not frighten me; I had always pictured the fields as one large
object with many dimensions, and in a way that is right, for at every point of our spacetime there is an E8 at right
angles to it. I climbed without fear of heights, far past E8, until I found where the ladder stops behaving, where our
own place on it is, and where the building blocks of our universe sit. My naivety and my training as an engineer together
made moves that felt natural to me, and that someone trained in physics might well have set aside. Only late did I
notice that the shape I had climbed into is the shape string theory has too, the one I had read about as a teenager in
*The Elegant Universe*: a small curled-up space at every point, whose shape decides the particles. Theirs comes in some
10^500 variants that someone has to choose among; mine built itself, one plain question about the mathematics at a
time, and it is E8, which has no variants at all.

And the higher I climbed, the more one question nagged at me: this cannot be that easy. Why was I seeing the standard
model after a few ticks? Was I imagining things? Was my AI agent making it up? The first rungs had been built in quick
code I never read, and everything worked as if by a miracle, which is exactly what made me suspicious. I did two
things about it. I looked over the fence, at everyone who had walked near this ground, because if an amateur gets here
this quickly, others must have been here before. They had. There was the attempt I had heard of, to fit everything
into E8. Others had climbed the same ladder above E8, starting from gravity and strings and bringing spacetime with
them. Some had asked whether the quantum universe runs on a simple machine underneath; others had found the standard
model hiding in a small piece of algebra. Each of them holds a piece of what I found. None of them, as far as I can
see, started in E8 with nothing but whole numbers and simply kept climbing.

The other thing I did was move to proofs, written in a language where a computer checks every step, to show myself I
was not seeing things. It held up remarkably well. That first crystal of proofs grew further than I had ever imagined,
and in it I saw all of physics: not separate laws for particles, for black holes, for heat and information and the
quantum, but one structure, the one I had glimpsed at the start, crystallised around ticks and bits. Then I saw that the
crystal was dirty. Known laws had been written into it and the rest grown around them, and that is cheating: the simple
idea has to carry everything. So I grew it again from scratch, careful to let nothing in from outside. The Lean crystal
behaved like the path in my mind: we grew it, recrystallised it, and what kept being used set firm. It comes
remarkably far. Under the periodic table, under the atom, under nuclear decay, I now see the same structure, and we are
not tuning numbers but building it well enough that it gives them. Some of it surprised me. I did not want other universes
in the picture, but the mathematics kept pointing at them, and their overlap gives a share of dark matter close to the
one we measure.

Five weeks in, the picture is as simple as the one I started with. Ticks make chronons; 240 chronons make one holon,
one E8; and that is all the machine does. Everything else happens at the modem, where what is counted becomes what is
measured, and seen through it, what comes out looks like physics. Nor could I have built any of it without the
thousands who worked out the laws and measured the numbers. They are the puzzle pieces, and without such good coverage
of the pieces there would have been nothing to fit together. In places they did not quite fit in standard physics. We
did not change the pieces; we tilted our view until they did. Where they still do not fit, the gap stays open.

## Built like a software project

Proofs were one check. The others came from my trade. For fifteen years I have built software, and I treated this
as a software project from the first days. The runs are builds, each with its notes. A claim that turns out wrong is a
bug. An open question is a ticket that can be closed, and here every one of them is an issue in the repository. The
structure grew as the work grew: a registry of every claim, a build that checks every proof, pipelines, caches, a site
generated from the sources. When it was time to make it public, the repository nearly wrote itself, because I know how
a large project with many contributors has to be laid out.

One habit from that work mattered more than the rest. For years I built systems where the description of a system is
the system: you write down what should exist, a machine builds it, and checks run all the time to tell you when the
running system and its description have drifted apart. Engineers call this infrastructure as code. It changed how I
work. Nothing counts until it is written in a form that can be checked, and a change is judged by what it breaks.

Here we do the same with physics, in the language I think in: a program whose tests are the laws. Every idea, every reading, becomes a piece of code with a test. A premise is a setting in one table. When we
change it, the tests show what moves. Every gap is a failing test with its target written on it, and we never adjust a
test to make it pass. It is physics as code.

To a physicist this will look like over-engineering to the nth degree. (To a software engineer, physicists' code often
looks like one-letter variables all the way down. Both are fair.) But it is the reason the work can be checked and
carried on by others, and above all it is the answer to the obvious worry about AI, the one that nagged me on the
climb: machines produce plausible nonsense at speed. So nothing here asks to be trusted. Every claim says how it is
checked: proven in Lean, computed by code anyone can run again, done by hand, or put in as an assumption, in the open.

One difference makes it science rather than engineering. In engineering you wrote the target, so you can always deploy
to it. Here the running system is the universe. We can read it, through measured results and published laws, but
never deploy to it. Those measurements are the checks we did not write ourselves, and they have the last word.

## What I take from it

I think I saw something about learning. The ideas at the root of this are simple enough to explain to a pupil. What
stops most pupils is the notation and the drill, and that is exactly the part a machine can now carry. A year of good
explanations (the kind of videos 3Blue1Brown makes), a habit of checking your own work, and an AI to do the writing
down with you might be enough to reach the kind of questions this work reaches. I am a normal person with a normal
education, and this is what came out of it.

Whether the physics holds is another matter, and not mine to decide. What it needs now is a physicist who takes it
seriously enough to think it through and look for where it breaks. I would love that. If you find where it breaks,
open an issue: it is a bug report, and I will be glad of it.

Thomas Misera, December 2026
