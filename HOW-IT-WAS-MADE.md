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

I wanted to understand the world I live in, how it works. The picture I started from is simple: count in whole
numbers, zeros and ones, one tick after another; add the counts up and take their ratios; watch small rings of two,
three and five click along. You do not need to be Einstein to follow that. Very early on I saw physics in it, and then
I saw gravity in it. That gave me the question: gravity and whole numbers, the quantum, are known not to fit together,
so what exactly is the holdup with quantizing gravity? I thought I would find out what the holdup is. Not in a million
years did I think I would end up with a framework that seems to fit what we observe rather well.

My knowledge is broad and, in most places, fairly shallow. I know what a Lorentzian form is the way a reader of
popular science knows it, geometrically, not from having done the exercises. I did mathematics at school and at
university, and I loved the ideas and struggled with the rote learning. Where I do have solid ground is in the basics
of my own trade: discrete mathematics, Boolean algebra, knowledge engineering. What is hard, and what stopped me for
years, is writing ideas down in the notation of mathematics and physics, at the depth where they either hold or break.

## What the machines did, and what I did

I worked with AI agents, Claude and Gemini. They put my thoughts into mathematics, checked whether the mathematics
holds together, found the logical flaws quickly, and tested whether the result tells the story of the measured world.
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

Two more things came from my side, and the first is the one I find hardest to put into words. It is not only that I
held more of the work in mind than any agent could. Something happened in that holding: a synthesis. The machines
brought pieces, many of them, from everything they had read. I chose among them. Some fitted at once. Some were clunky,
and I laid them beside the path as building blocks that might come in handy later, and some did. The machines also
brought a physicist's reflex, and I fought it regularly: reach for a number, try a fit, look for the physics too
eagerly, instead of thinking it through with the pieces we already had.

The knowledge in my mind is not a list. It is a loose net, weighted by how much each piece has been trusted, and using
it changes it. A connection that carries a step gets stronger; one that is never used loosens. The paths that keep
being walked become the path. None of its stones is screwed down: any one can still be lifted out, and some were. But
the more a path is used, the harder its stones are to move. The Lean crystal grew the same way. We grew it,
recrystallised it, and what kept being used set firm. That is how the path was built: not seen once and then followed,
but laid stone by stone and cemented by walking on it. The machines brought the stones; the walking was mine.

The second is the zoom. The machines can work through every detail, and
that is a strength, but again and again someone has to step back and ask what we actually want, and there are several
levels of stepping back. They had to be told to zoom out. People call this kind of pairing a centaur, a human head on a
machine's body, and for someone with broad, shallow knowledge it works remarkably well.

The steering wheel was something else again: a geometric view. I see shapes, literally, in my mind. Often I cannot say
where they come from. I would tell the machines that I see a structure there, or that I have a hunch: the lens is
missing from the screen; we see the average of the layers; we all face the same wall, so the direction comes for free.
These were simple shapes, not calculations, and they turned out to be right far more often than I would expect by
chance. Maybe that is no accident. The structure underneath is geometry (E8, its projections, the golden ratio,
old maps like Mercator's), and there are only a few simple shapes it can take, so a mind that sees shapes is searching
where the answers are. The machines turned each hunch into mathematics and tested it; the hunch chose where to look.
When the work is done I will go back through the logs and count how many of my hunches held, the misses included.

## Built like a software project

For fifteen years I have built software, and I treated this as a software project from the first days. The runs are
builds, each with its notes. A claim that turns out wrong is a bug. An open question is a ticket that can be closed,
and here every one of them is an issue in the repository. The structure grew as the work grew: a registry of every
claim, a build that checks every proof, pipelines, caches, a site generated from the sources. When it was time to make
it public, the repository nearly wrote itself, because I know how a large project with many contributors has to be laid
out.

One habit from that work mattered more than the rest. For years I built systems where the description of a system is the system: you write down what should exist, a machine builds it, and checks run all the time to tell you when the running world and its description have drifted apart. Engineers call this infrastructure as code. It changed how I work. Nothing counts until it is written in a form that can be checked, and a change is judged by what it breaks.

Here we do the same with physics. Every idea, every reading, becomes a piece of code with a test. A premise is a setting in one table. When we change it, the tests show what moves. When a test fails, we say so and never adjust it to pass. It is physics as code.

One difference makes it science rather than engineering. In engineering you wrote the target, so you can always deploy to it. Here the running system is the universe. We can read it, through measured results and published laws, but never deploy to it. Those measurements are the checks we did not write ourselves, and they have the last word.

To a physicist this will look like over-engineering to the nth degree. (To a software engineer, physicists' code often
looks like one-letter variables all the way down.) But it is the reason the work can be checked and carried on by
others, and above all it is the answer to the obvious worry about AI: machines produce plausible nonsense at speed. So
nothing here asks to be trusted. Every claim says how it is checked: proven in Lean, computed by code anyone can run
again, done by hand, or put in as an assumption, in the open. The build checks the proofs.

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
